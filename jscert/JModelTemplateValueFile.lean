import JModelTemplateVisit
import Test262TemplateValues

/-!
Literal comparisons, direct eval and tagged calls. Eval resolves the
intrinsic in the caller's mode and passes it the actual argument text.
The existing parse evidence is recovered from the evaluated result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TemplateValueFile
open Test262 Test262.TemplateValues
open AsyncMachine (Ends)
open TemplateVisit (Counts Visits)
open Values (Text)

def direct (strict : Bool) (s : Text) : Flow.Linear.Code EvalScopes.State EvalResult.Completion :=
  .action (EvalResult.perform Eval.engine true ⟨strict,true⟩ (.primitive (.text s))) "invalid eval"

def BasicResult (strict : Bool) : Basic → Prop
  | .simple l r => Ends (.done l) () r ()
  | .evaluated s v =>
    Ends (ImmutableMachine.ask (fun ctx => EvalScopes.lookupValue ctx strict "eval"))
      Eval.initial (EvalScopes.global,EvalScopes.evaluator,Eval.initial.heap) Eval.initial ∧
    Ends (direct strict s) Eval.initial (.normal (.primitive (.text v))) Eval.initial

theorem basic {strict : Bool} {q : Basic} : BasicResult strict q ↔ q.Observed strict := by
  cases q with
  | simple l r =>
    rw [BasicResult,Basic.Observed,AsyncMachine.relation,Flow.Linear.runs_iff,
      Flow.Linear.effect,Option.some.injEq,Prod.mk.injEq]
    exact ⟨And.left,fun e => ⟨e,rfl⟩⟩
  | evaluated s v =>
    rw [BasicResult,Basic.Observed,ImmutableMachine.query,direct,ImmutableMachine.action,
      EvalResult.perform_iff,EvalScopes.lookupValue_iff]
    exact ⟨fun ⟨⟨resolved,_⟩,ran⟩ =>
      ⟨resolved,Eval.parsed ((Eval.performs strict s v).mpr ran),ran⟩,
      fun ⟨resolved,_,ran⟩ => ⟨⟨resolved,rfl⟩,ran⟩⟩

def Last (strict : Bool) : Option Basic → Prop
  | none => True
  | some q => BasicResult strict q

theorem last {strict : Bool} {q : Option Basic} : Last strict q ↔ Trailing strict q := by
  cases q with
  | none => exact Iff.rfl
  | some => exact basic

def Evidence (strict : Bool) : TemplateValues.Program → Prop
  | .basic q => BasicResult strict q
  | .counted c tags final =>
    tags ≠ [] ∧ (∃ t, Counts c (VariableGlobal.global c.name) Template.start 0 tags c.one t) ∧
      Last strict final
  | .arrows tags => tags ≠ [] ∧ ∃ t, Visits Template.start 0 tags t

theorem effects {strict : Bool} {p : TemplateValues.Program} : Evidence strict p ↔ Effects strict p := by
  cases p with
  | basic => exact basic
  | counted => exact and_congr Iff.rfl (and_congr
      (exists_congr fun _ => TemplateVisit.counts ready) last)
  | arrows => exact and_congr Iff.rfl (exists_congr fun _ => TemplateVisit.visits ready)

theorem file {W Q R : Type} (sys : Flow.System W Q R) (s : W) {strict : Bool} {src : String} :
    TemplateValues.Pass strict src ↔
      Accepted sys s TemplateValues.lex TemplateValues.parse strict src (Evidence strict) := by
  rw [accepted_iff]
  exact ⟨fun ⟨ts,p,h,r,d⟩ => ⟨ts,p,h,r,effects.mpr d⟩,
    fun ⟨ts,p,h,r,d⟩ => ⟨ts,p,h,r,effects.mp d⟩⟩

end JsProof.JSCert.Registered.TemplateValueFile
