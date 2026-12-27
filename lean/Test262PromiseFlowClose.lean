import Test262PromiseFlowSyntax

/-!
IteratorClose according to ECMA-262 (2025) section 7.4.11. GetMethod and Call run before the original throw completion is prioritized. Their observable writes remain even if the close itself throws. A non-object result is checked only on the normal incoming path.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseFlow
inductive Completion where
  | normal
  | thrown (why : Cause)
  deriving Repr

inductive Inner where
  | absent
  | primitive
  | object
  | thrown (why : Cause)
  deriving Repr

def Cleanup.inner : Cleanup → Inner × Trace
  | .missing | .undef | .null => (.absent,[.getReturn])
  | .invalid _ => (.thrown .typeError,[.getReturn,.cleanupFailed .typeError])
  | .getterThrows e => (.thrown e,[.getReturn,.cleanupFailed e])
  | .log k object =>
    (if object then .object else .primitive,[.getReturn,.callReturn,.write k])
  | .throws k e => (.thrown e,[.getReturn,.callReturn,.write k,.cleanupFailed e])

def Inner.finish (r : Inner) : Completion → Completion
  | .thrown e => .thrown e
  | .normal =>
    match r with
    | .absent | .object => .normal
    | .thrown e => .thrown e
    | .primitive => .thrown .typeError

def close (done : Bool) (method : Cleanup) (incoming : Completion) : Completion × Trace :=
  if done then (incoming,[])
  else
    let result := method.inner
    (result.1.finish incoming,result.2)

theorem no_close (method : Cleanup) (incoming : Completion) :
    close true method incoming = (incoming,[]) := rfl

theorem preserve_throw (done : Bool) (method : Cleanup) (e : Cause) :
    close done method (.thrown e) = (.thrown e,if done then [] else method.inner.2) := by
  cases done <;> rfl

theorem non_callable (v : Invalid) (e : Cause) :
    close false (.invalid v) .normal =
      (.thrown .typeError,[.getReturn,.cleanupFailed .typeError]) ∧
    close false (.invalid v) (.thrown e) =
      (.thrown e,[.getReturn,.cleanupFailed .typeError]) := ⟨rfl,rfl⟩

theorem primitive_return (k : Counter) (e : Cause) :
    close false (.log k false) .normal =
      (.thrown .typeError,[.getReturn,.callReturn,.write k]) ∧
    close false (.log k false) (.thrown e) =
      (.thrown e,[.getReturn,.callReturn,.write k]) := ⟨rfl,rfl⟩

theorem cleanup_effect (k : Counter) (e other : Cause) :
    close false (.throws k other) (.thrown e) =
      (.thrown e,[.getReturn,.callReturn,.write k,.cleanupFailed other]) := rfl

theorem nullish (e : Completion) :
    close false .null e = (e,[.getReturn]) ∧ close false .undef e = (e,[.getReturn]) := by
  cases e <;> exact ⟨rfl,rfl⟩

theorem empty_close_iff (done : Bool) (method : Cleanup) (why : Cause) :
    (close done method (.thrown why)).2 = [] ↔ done = true := by
  cases done with
  | true => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | false =>
    constructor
    · intro h; cases method <;> cases h
    · intro h; cases h

theorem writes_append (k : Counter) (xs ys : Trace) :
    writes k (xs ++ ys) = writes k xs + writes k ys := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih =>
    cases x <;> try exact ih
    rw [List.cons_append,writes,writes]
    split
    · rw [ih,Nat.succ_add]
    · exact ih

theorem close_writes (k : Counter) (done object : Bool) (e : Cause) :
    writes k (close done (.log k object) (.thrown e)).2 = if done then 0 else 1 := by
  cases done with
  | true => rfl
  | false =>
    change writes k [.getReturn,.callReturn,.write k] = 1
    simp [writes]

end JsProof.Test262.PromiseFlow
