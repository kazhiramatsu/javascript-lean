import ObjectIteratorLazy

/-! ECMA-262 (2025) §§27.1.2.1, 27.5.1 and 27.5.3.
This first dispatch stage handles fresh suspended generators and
iterator helpers. Same-brand resumptions are left to their own machines.
Helper return demands [[UnderlyingIterator]] before examining state. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Iteration.CrossBrand

inductive Brand where
  | empty | helper
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Method where
  | next | leave | raise
  deriving Repr, DecidableEq, Lean.ToExpr

def Method.label : Method → String
  | .next => "next"
  | .leave => "return"
  | .raise => "throw"

structure Slots where
  brand : Brand
  underlying : Option Record

def ordinary : Slots := ⟨.empty,none⟩
def helper (r : Record) : Slots := ⟨.helper,some r⟩

inductive Failure where
  | wrongBrand | missingUnderlying | undefinedBase
  deriving Repr, DecidableEq, Lean.ToExpr

def resume (required : Brand) (g : Slots) : Option Failure :=
  if g.brand = required then none else some .wrongBrand

def failure (owner : Brand) (m : Method) (g : Slots) : Option Failure :=
  match owner,m with
  | .helper,.raise => none
  | .helper,.leave => if g.underlying.isSome then none else some .missingUnderlying
  | _,_ => resume owner g

inductive Rejected : Brand → Method → Slots → Failure → Prop where
  | generator {m g} : g.brand ≠ .empty → Rejected .empty m g .wrongBrand
  | helperNext {g} : g.brand ≠ .helper → Rejected .helper .next g .wrongBrand
  | helperReturn {g} : g.underlying = none → Rejected .helper .leave g .missingUnderlying

theorem failure_iff {owner m g cause} :
    failure owner m g = some cause ↔ Rejected owner m g cause := by
  constructor
  · intro ok
    cases owner with
    | empty =>
      change resume .empty g = some cause at ok
      unfold resume at ok
      split at ok
      · cases ok
      · next bad => cases ok; exact .generator bad
    | helper =>
      cases m with
      | raise => cases ok
      | next =>
        change resume .helper g = some cause at ok
        unfold resume at ok
        split at ok
        · cases ok
        · next bad => cases ok; exact .helperNext bad
      | leave =>
        rw [failure] at ok
        cases hit : g.underlying <;> rw [hit] at ok
        · cases ok; exact .helperReturn hit
        · cases ok
  · intro ok
    cases ok with
    | generator bad => change resume .empty _ = _; rw [resume,ite_eq_right bad]
    | helperNext bad => change resume .helper _ = _; rw [resume,ite_eq_right bad]
    | helperReturn missing => rw [failure,missing]; rfl

theorem reject_helper (m : Method) (r : Record) :
    Rejected .empty m (helper r) .wrongBrand := .generator (by intro bad; cases bad)

theorem reject_generator :
    Rejected .helper .next ordinary .wrongBrand ∧
    Rejected .helper .leave ordinary .missingUnderlying :=
  ⟨.helperNext (by intro bad; cases bad),.helperReturn rfl⟩

end JsProof.Objects.Iteration.CrossBrand
