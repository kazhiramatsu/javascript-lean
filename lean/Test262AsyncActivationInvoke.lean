import Test262AsyncActivationFrame
import Test262AsyncEdgeComplete

/-!
The frame's final state and its ordered assertion prefix precede
promise reactions. No mutation of the parameter can occur following a
failed first check. Other calls project the receiver, prototype or
initializer result needed by their respective observers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncActivation
structure Writes where
  defaultValue : Option Nat
  index : Nat
  expectedParameter : Nat
  parameter : Nat
  expectedIndex : Nat
  actual : Nat
  deriving DecidableEq

inductive Step where
  | writeIndex (n : Nat)
  | checkParameter (v : V) (n : Nat)
  | writeParameter (n : Nat)
  | checkIndex (v : Option V) (n : Nat)
  deriving DecidableEq

structure Result where
  finalFrame : Frame
  log : List Step
  first : Bool
  second : Option Bool
  deriving DecidableEq

def Writes.invoke (w : Writes) (strict : Bool) : Result :=
  let f := enter strict w.defaultValue.isSome (num w.actual)
  let s := f.writeIndex (num w.index)
  let start := [Step.writeIndex w.index,.checkParameter s.a.value w.expectedParameter]
  if s.a.value = num w.expectedParameter then
    let t := s.writeParameter (num w.parameter)
    ⟨t,start ++ [.writeParameter w.parameter,.checkIndex t.slot w.expectedIndex],true,
      some (decide (t.slot = some (num w.expectedIndex)))⟩
  else ⟨s,start,false,none⟩

def Writes.mapped (w : Writes) (strict : Bool) := linked strict w.defaultValue.isSome

def Writes.readParameter (w : Writes) (strict : Bool) : V :=
  if w.mapped strict then num w.index else num w.actual

def Writes.readIndex (w : Writes) (strict : Bool) : V :=
  if w.mapped strict then num w.parameter else num w.index

theorem Writes.prefix (w : Writes) (strict : Bool) :
    let r := w.invoke strict
    let v := w.readParameter strict
    let i := w.readIndex strict
    let before := [Step.writeIndex w.index,.checkParameter v w.expectedParameter]
    if v = num w.expectedParameter then
      r.log = before ++ [.writeParameter w.parameter,.checkIndex (some i) w.expectedIndex] ∧
      r.finalFrame.Bound (w.mapped strict) (num w.parameter) i ∧
      r.first = true ∧ r.second = some (decide (i = num w.expectedIndex))
    else
      r.log = before ∧ r.finalFrame.Bound (w.mapped strict) v (num w.index) ∧
      r.first = false ∧ r.second = none := by
  let s := (enter strict w.defaultValue.isSome (num w.actual)).writeIndex (num w.index)
  have live : s.Bound (w.mapped strict) (w.readParameter strict) (num w.index) ∧
      (s.writeParameter (num w.parameter)).Bound (w.mapped strict) (num w.parameter)
        (w.readIndex strict) :=
    aliases strict w.defaultValue.isSome (num w.actual) (num w.index) (num w.parameter)
  have param := live.1.read.1
  have index := live.2.read.2
  dsimp only [invoke]
  unfold s at param index
  rw [param]
  split
  · refine ⟨?_,live.2,rfl,?_⟩
    · rw [index]
    · rw [index]
      by_cases eq : w.readIndex strict = num w.expectedIndex
      · rw [decide_eq_true (congrArg some eq),decide_eq_true eq]
      · have ne : some (w.readIndex strict) ≠ some (num w.expectedIndex) :=
          fun h => eq (Option.some.inj h)
        rw [decide_eq_false ne,decide_eq_false eq]
  · exact ⟨rfl,live.1,rfl,rfl⟩

theorem Writes.both_iff (w : Writes) (strict : Bool) :
    (w.invoke strict).first = true ∧ (w.invoke strict).second = some true ↔
    w.readParameter strict = num w.expectedParameter ∧
    w.readIndex strict = num w.expectedIndex := by
  have h := w.prefix strict
  dsimp only at h
  split at h
  · rename_i eq
    rw [h.2.2.1,h.2.2.2]
    exact ⟨fun p => ⟨eq,of_decide_eq_true (Option.some.inj p.2)⟩,
      fun p => ⟨rfl,congrArg some (decide_eq_true p.2)⟩⟩
  · rename_i ne
    rw [h.2.2.1]
    exact ⟨fun p => False.elim (Bool.false_ne_true p.1),fun p => False.elim (ne p.1)⟩

inductive Profile where
  | immediate | reaction | mapped | helper
  deriving DecidableEq

inductive Program where
  | fresh (declaration : Bool)
  | expectRejection
  | receives
  | direct
  | arguments (w : Writes)
  deriving DecidableEq

def Program.profile : Program → Profile
  | .fresh _ => .immediate
  | .expectRejection | .receives => .reaction
  | .direct => .helper
  | .arguments w => if w.defaultValue.isSome then .reaction else .mapped

def Profile.admits (p : Profile) (strict : Bool) : Bool :=
  match p with
  | .mapped | .helper => !strict
  | _ => true

/-- The source's omitted executor and null initializer target are both
non-callable. The consumer expects rejection only in the latter case. -/
inductive NonCallable where
  | null | missing

def operand : NonCallable → V
  | .null => .primitive .null
  | .missing => .undef

def primitiveFailure (v : V) : Bool :=
  match v with
  | .primitive _ => true
  | _ => false

theorem non_callable (x : NonCallable) : primitiveFailure (operand x) = true := by
  cases x <;> rfl

inductive Client where
  | instanceCheck (observed : Bool)
  | forwarded (observed : Bool)
  | helper (observed : Bool)
  | arguments (first : Bool) (second : Option Bool)
  | rejection (abrupt : Bool)
  | orphan (called failed : Bool)
  deriving DecidableEq

def Program.client (strict : Bool) : Program → Client
  | .fresh _ => .instanceCheck (decide (promiseInstance = some true))
  | .receives => .forwarded (decide (bindThis 3 strict (.explicit 4) = .object 4))
  | .direct => .helper (decide (bindThis 3 strict .absent = .object 3))
  | .expectRejection => .rejection (primitiveFailure (operand .null))
  | .arguments w =>
    let r := w.invoke strict
    .arguments r.first r.second

end JsProof.Test262.AsyncActivation
