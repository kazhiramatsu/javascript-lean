import Test262StringMatchCreationInvoke

/-! Repeated calls use the same installed function and carry the
updated heap, including conversion and invocation counters. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.StringMatchCreation

structure Program where
  mode : Mode
  actions : List Action
  deriving Repr, Lean.ToExpr

def run (f : Hook) : List Action → StringFlags.Realm → Option StringFlags.Realm
  | [],r => some r
  | a :: tail,r => do run f tail (← step f r a)

inductive Runs (f : Hook) : List Action → StringFlags.Realm → StringFlags.Realm → Prop
  | done : Runs f [] r r
  | next : Step f r a t → Runs f tail t u → Runs f (a :: tail) r u

theorem runs (ok : run f actions r = some u) : Runs f actions r u := by
  induction actions generalizing r with
  | nil => cases ok; exact .done
  | cons _ _ ih =>
    obtain ⟨_,first,rest⟩ := Objects.Assign.bind_some_iff.mp ok
    exact .next (stepped first) (ih rest)

def check (p : Program) := !p.actions.isEmpty &&
  match install p.mode with
  | none => false
  | some (f,r) => (run f p.actions r).isSome

def Verified (p : Program) := p.actions.isEmpty = false ∧
  ∃ f r t, Installed p.mode f r ∧ Runs f p.actions r t

theorem verified (ok : check p = true) : Verified p := by
  rw [check,Bool.and_eq_true,Bool.not_eq_true'] at ok
  refine ⟨ok.1,?_⟩
  have success := ok.2
  split at success
  next => cases success
  next f r assigned =>
    cases trace : run f p.actions r with
    | none => rw [trace] at success; cases success
    | some t => exact ⟨f,r,t,installed assigned,runs trace⟩

end JsProof.Test262.StringMatchCreation
