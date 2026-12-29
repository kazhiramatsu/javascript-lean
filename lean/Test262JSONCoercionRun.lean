import Test262JSONCoercionSetup

/-! The string-hint conversion is run exactly once. Only a normal
primitive result can enter ParseJSON. Abrupt conversions retain the
callback state, thrown identity and final log entry. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONCoercion
open Values Objects
open OwnCheck (State Element Context)

inductive Expect where
  | json (expected : JSONDirect.Expected)
  | userError
  | typeError
  deriving Repr, Lean.ToExpr

structure Query where
  fields : List Element
  want : Expect
  deriving Repr, Lean.ToExpr

abbrev Program := List Query

def accepts : Expect → Outcome Context Objects.Value → Bool
  | .json e,(.normal (.primitive d),_) => JSONDirect.accepts none (.scalar (.plain d)) e
  | .userError,(.throwValue (.object id),s) => raised s id
  | .typeError,(.typeError,_) => true
  | _,_ => false

inductive Observed : Expect → Outcome Context Objects.Value → Prop where
  | normal (parsed : JSONDirect.Observation none (.scalar (.plain d)) e) :
      Observed (.json e) (.normal (.primitive d),s)
  | raised (actual : HarnessError s err) : Observed .userError (.throwValue (.object err),s)
  | wrongType : Observed .typeError (.typeError,s)

theorem observed {e out} (ok : accepts e out = true) : Observed e out := by
  obtain ⟨result,s⟩ := out
  cases e with
  | json =>
    cases result with
    | typeError | throwValue => cases ok
    | normal v =>
      cases v with
      | object | symbol => cases ok
      | primitive => exact .normal (JSONDirect.accepted ok)
  | userError =>
    cases result with
    | typeError | normal => cases ok
    | throwValue v =>
      cases v with
      | primitive | symbol => cases ok
      | object => exact .raised (harness_error ok)
  | typeError =>
    cases result with
    | normal | throwValue => cases ok
    | typeError => exact .wrongType

def perform (q : Query) :=
  (setup q.fields).any fun s => (convert s).any (accepts q.want)

def Executed (q : Query) :=
  ∃ s out, Installs fresh q.fields s ∧ Converted s out ∧ Observed q.want out

theorem executed {q} (ok : perform q = true) : Executed q := by
  unfold perform at ok
  cases start : setup q.fields with
  | none => rw [start] at ok; cases ok
  | some s =>
    rw [start] at ok
    change (convert s).any (accepts q.want) = true at ok
    cases done : convert s with
    | none => rw [done] at ok; cases ok
    | some out =>
      rw [done] at ok
      exact ⟨s,out,installed start,conversion.mp done,observed ok⟩

def check (p : Program) := !p.isEmpty && p.all perform

def Verified (p : Program) := (!p.isEmpty) = true ∧ ∀ q ∈ p, Executed q

theorem verified {p} (ok : check p = true) : Verified p := by
  obtain ⟨someTests,all⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨someTests,fun q mem => executed ((checked_all _ _).mp all q mem)⟩

end JsProof.Test262.JSONCoercion
