import Test262IteratorValidate

/-! Both direct inherited calls and explicit primitive receivers enter
GeneratorValidate. Success at the assertion requires a TypeError.
Each call via the mutable binding reads the value most recently stored. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorBrand
open Objects
open IteratorObjects
open StringScripts (World proto Atom)

structure Request where
  value : Atom
  typeError : Bool
  deriving Lean.ToExpr

inductive Program where
  | derived (x : Source) (typeError : Bool)
  | borrowed (x : Source) (inputs : List Request)
  deriving Lean.ToExpr

def ask (x : Source) (h : World) (r : Request) : Option World := do
  let (v,t) ← StringScripts.atom r.value h
  let u ← explicitCall x t
  if r.typeError && decide (validate x x.kind v = .typeError) then return u else none

def Asked (x : Source) (h : World) (r : Request) (u : World) :=
  ∃ v t, StringScripts.atom r.value h = some (v,t) ∧ Explicit x t u ∧
    r.typeError = true ∧ validate x x.kind v = .typeError

theorem asked (ok : ask x h r = some u) : Asked x h r u := by
  obtain ⟨⟨v,t⟩,value,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨w,read,last⟩ := Assign.bind_some_iff.mp rest
  split at last
  next yes =>
    cases last
    rw [Bool.and_eq_true,decide_eq_true_eq] at yes
    exact ⟨v,t,value,explicit_lookup read,yes⟩
  next => cases last

def run (x : Source) (h : World) : List Request → Option World
  | [] => some h
  | r :: rs => do run x (← ask x h r) rs

inductive Runs (x : Source) : World → List Request → World → Prop where
  | done : Runs x h [] h
  | cons : Asked x h r t → Runs x t rs u → Runs x h (r :: rs) u

theorem executed (ok : run x h rs = some u) : Runs x h rs u := by
  induction rs generalizing h with
  | nil => cases ok;exact .done
  | cons r rs ih =>
    obtain ⟨t,first,rest⟩ := Assign.bind_some_iff.mp ok
    exact .cons (asked first) (ih rest)

def closure (x : Source) := x.heap.allocate (proto x.kind.functionPrototype)

def check : Program → Bool
  | .derived x expected => Strings.allowed x.input && expected
  | .borrowed x rs => Strings.allowed x.input && (run x (closure x).2 rs).isSome

inductive Verified : Program → Prop where
  | derived : Started x → Inherited x x.child.1 x.child.2 → Verified (.derived x true)
  | borrowed : Started x → x.heap.node (closure x).1 = none →
      Runs x (closure x).2 rs u → Verified (.borrowed x rs)

theorem verified (ok : check p = true) : Verified p := by
  cases p with
  | derived x expected =>
    rw [check,Bool.and_eq_true] at ok
    obtain ⟨valid,rfl⟩ := ok
    exact .derived (started valid) (inherited (started valid))
  | borrowed x rs =>
    rw [check,Bool.and_eq_true] at ok
    obtain ⟨valid,runOk⟩ := ok
    cases hit : run x (closure x).2 rs with
    | none => rw [hit] at runOk;cases runOk
    | some u =>
      exact .borrowed (started valid)
        (x.heap.allocate_fresh (proto x.kind.functionPrototype)) (executed hit)

end JsProof.Test262.IteratorBrand
