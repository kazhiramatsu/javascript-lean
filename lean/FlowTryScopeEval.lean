import FlowTryScopeCells
import FlowEvalInterval
import Test262TryScopeBind

/-!
The default expression decodes a separate Script. Its single var name
passes through the variable-environment interval scan before any write.
Only the authenticated sloppy syntax can select this route.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryScopeComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open ParameterScope (Store Region Chain globals parameters variables)
open ParameterScopeComposition (put put_eq assign assign_eq save save_eq)
open Values (Datum Text)
open TryScope (Effect)
variable {s t : Store} {env : Chain} {a : Effect} {as bs : List Effect}
open TryScope (Pattern Payload asArray)
variable {pat : Pattern} {payload : Payload} {src : Text}

def perform (strict : Bool) (frames : ScopeEval.Interval) (code : Text) :
    Code Store ScopeEval.Plan :=
  fetch (ScopeEval.Inner.parse code) fun decl =>
    (EvalInterval.route strict frames decl.name).bind fun place => .done ⟨decl,place⟩

theorem perform_eq (strict : Bool) (frames : ScopeEval.Interval) (code : Text) (s : Store) :
    effect (perform strict frames code) s =
      (ScopeEval.perform strict frames code).map fun plan => (plan,s) := by
  rw [perform,Flow.Linear.lookup,ScopeEval.perform]
  cases ScopeEval.Inner.parse code with
  | none => rfl
  | some decl =>
    dsimp only [Bind.bind,Option.bind]
    rw [sequence,EvalInterval.route_eq]; rfl

def evalWrite (src : Text) : Code Store Unit :=
  (perform false [["_"]] src).bind fun plan =>
    require (plan.declaration.name = "x") <|
      match plan.place with
      | .caller => fetch plan.declaration.initial fun v => assign "x" parameters (.value v)
      | _ => .blocked "eval cannot update the surrounding variable"

theorem evalWrite_eq (src : Text) (s : Store) :
    store (evalWrite src) s = TryScope.evalWrite src s := by
  rw [evalWrite,store_bind,perform_eq,TryScope.evalWrite]
  cases ScopeEval.perform false [["_"]] src with
  | none => rfl
  | some plan =>
    obtain ⟨⟨name,initial⟩,place⟩ := plan
    dsimp only [Option.map,Bind.bind,Option.bind]
    rw [store_require]
    cases place <;> cases initial <;> cases (guard (name = "x") : Option Unit)
    all_goals first | rfl | exact assign_eq ..

theorem eval_evidence (run : Trace (evalWrite src) s () t)
    (missing : s.slot .parameter "x" = none) :
    ∃ v, ScopeEval.Performed false [["_"]] src ⟨⟨"x",some v⟩,.caller⟩ ∧
      t = s.put .global "x" (some (.value v)) := by
  rw [Trace,store_trace,evalWrite_eq] at run
  exact TryScope.eval_evidence run missing

end JsProof.Test262.TryScopeComposition
