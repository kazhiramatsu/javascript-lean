import JModelArrayCaptureCtor
import FlowClassSpeciesEditCall
import FlowClassSpeciesFile

/-! A single captured constructor serves each of the five array
operations. Keep argument evaluation, lookup, callback and destination
writes in their original order. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.SpeciesCaptureVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence require require_iff)
open Test262.SpeciesCaptures (Realm V Entry slots Operation)
open Test262.SpeciesScripts.SpeciesFlow (Code ResultCode)
open Test262.SpeciesScripts (initial)
variable {p : SpeciesCaptures.Program} {plan : SpeciesCaptures.Plan}
  {h t u : Realm} {n fn self : Nat}

open Test262.SpeciesScripts.SpeciesFlow (hooks hooks_ok)
open Test262.SpeciesEdits.EditFlow (arguments arguments_effect)

def callbacks (plan : SpeciesCaptures.Plan) : Flow.Callback.Replacement.Methods SpeciesScripts.State :=
  { hooks with allocate := allocate plan }

theorem callbacks_ok (plan) : Flow.Callback.Replacement.Models (callbacks plan) plan.ops :=
  ⟨hooks_ok.base,hooks_ok.invoke,fun i n => Flow.SpeciesChoice.create_iff (models plan) i n,
    hooks_ok.create⟩

def appenders (plan : SpeciesCaptures.Plan) :
    Flow.ConcatSchedule.Methods SpeciesScripts.State Empty Empty :=
  let ed := { SpeciesEdits.EditFlow.methods with allocate := allocate plan }
  { SpeciesEdits.EditFlow.concatMethods with range :=
    { SpeciesEdits.EditFlow.concatMethods.range with edit := ed } }

theorem appenders_ok (plan) :
    Flow.ConcatSchedule.Models machine (appenders plan)
      (SpeciesEdits.concat (SpeciesCaptures.species plan.code plan.actor)) :=
  ⟨⟨⟨SpeciesEdits.EditFlow.models.base,
      fun i n => Flow.SpeciesChoice.create_iff (models plan) i n,
      SpeciesEdits.EditFlow.models.create,SpeciesEdits.EditFlow.models.put,
      SpeciesEdits.EditFlow.models.erase⟩,
    SpeciesEdits.EditFlow.concat_models.range.fresh,SpeciesEdits.EditFlow.concat_models.range.overflow⟩,
    rfl,SpeciesEdits.EditFlow.concat_models.isArray⟩

def edit (plan : SpeciesCaptures.Plan) (m : SpeciesEdits.Method) (args : List V) : ResultCode V :=
  match m with
  | .cut method => Flow.EditSchedule.invoke (appenders plan).range.edit
      ⟨.cut method,.object plan.source,args⟩ SpeciesScripts.budget
  | .concat => Flow.ConcatSchedule.invoke (appenders plan) .reserve
      (.object plan.source) args SpeciesScripts.budget

theorem edit_effect (plan m args h) :
    effect (edit plan m args) h = SpeciesEdits.invoke
      (SpeciesCaptures.species plan.code plan.actor) h plan.source args m := by
  cases m with
  | cut method =>
    exact Flow.Linear.effect_of_implements
      (Flow.EditSchedule.invoke_iff (appenders_ok plan).range.edit
        ⟨.cut method,.object plan.source,args⟩ SpeciesScripts.budget) h
  | concat =>
    exact Flow.Linear.effect_of_implements
      (Flow.ConcatSchedule.invoke_iff (appenders_ok plan)
        (.object plan.source) args SpeciesScripts.budget) h

def applyMethod (plan : SpeciesCaptures.Plan) : ResultCode V :=
  match plan.operation with
  | .map => Flow.Callback.Replacement.invoke (callbacks plan) plan.ops (plan.request .map)
      SpeciesScripts.budget
  | .filter => Flow.Callback.Replacement.invoke (callbacks plan) plan.ops (plan.request .filter)
      SpeciesScripts.budget
  | .edit m xs => (arguments xs).bind (edit plan m)

theorem applied {out : Objects.Completion V} : Runs machine (applyMethod plan) h out t ↔
    SpeciesCaptures.Applied plan h (out,t) := by
  rw [applyMethod,← SpeciesCaptures.run_iff,SpeciesCaptures.Plan.run]
  cases plan.operation with
  | map | filter => exact Flow.Callback.Replacement.invoke_iff (callbacks_ok plan) _ _
  | edit m xs =>
    rw [Flow.Linear.runs_iff,Flow.Linear.Gate.receiving (arguments_effect xs h)
      (g:=fun z => SpeciesEdits.invoke (SpeciesCaptures.species plan.code plan.actor)
        z.2 plan.source z.1 m) (fun args t => edit_effect plan m args t)]

end JsProof.JSCert.Registered.SpeciesCaptureVM
