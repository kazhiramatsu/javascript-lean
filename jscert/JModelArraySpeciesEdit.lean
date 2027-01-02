import JModelArraySpeciesMethods
import FlowClassSpeciesEditCall

/-! Argument evaluation is outside the copy operation. The cut trace
accounts for the actual work, including the caller's selected target. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.SpeciesPropertyVM
open Objects Test262
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence)
open Test262.SpeciesProperties (Constructor Property Store Realm State V Installed)
open Test262.SpeciesScripts.SpeciesFlow (Code ResultCode)

open Test262.SpeciesEditProperties (Plan ops)
open Test262.SpeciesEdits (edit concat invoke)
open Test262.SpeciesEdits.EditFlow (arguments arguments_effect)

def cutter (p : Plan) : Flow.EditSchedule.Methods SpeciesScripts.State Empty Empty :=
  { SpeciesEdits.EditFlow.methods with allocate := allocate p.ctor p.actor }

theorem cutter_ok (p : Plan) :
    Flow.EditSchedule.Models machine (cutter p) (edit (ops p.ctor p.actor)) :=
  ⟨SpeciesEdits.EditFlow.models.base,
    fun i n => Flow.SpeciesChoice.create_iff (models p.ctor p.actor) i n,
    SpeciesEdits.EditFlow.models.create,SpeciesEdits.EditFlow.models.put,
    SpeciesEdits.EditFlow.models.erase⟩

def appenders (p : Plan) : Flow.ConcatSchedule.Methods SpeciesScripts.State Empty Empty :=
  { SpeciesEdits.EditFlow.concatMethods with range :=
    { SpeciesEdits.EditFlow.concatMethods.range with edit := cutter p } }

theorem appenders_ok (p : Plan) :
    Flow.ConcatSchedule.Models machine (appenders p) (concat (ops p.ctor p.actor)) :=
  ⟨⟨cutter_ok p,SpeciesEdits.EditFlow.concat_models.range.fresh,
    SpeciesEdits.EditFlow.concat_models.range.overflow⟩,rfl,SpeciesEdits.EditFlow.concat_models.isArray⟩

def copy (p : Plan) (args : List V) : ResultCode V :=
  match p.method with
  | .cut m => Flow.EditSchedule.invoke (cutter p) ⟨.cut m,.object p.source,args⟩ SpeciesScripts.budget
  | .concat => Flow.ConcatSchedule.invoke (appenders p) .reserve (.object p.source) args SpeciesScripts.budget

theorem copy_effect (p args h) :
    effect (copy p args) h = invoke (ops p.ctor p.actor) h p.source args p.method := by
  rw [copy]
  cases p.method with
  | cut m =>
    exact Flow.Linear.effect_of_implements (Flow.EditSchedule.invoke_iff (cutter_ok p)
      ⟨.cut m,.object p.source,args⟩ SpeciesScripts.budget) h
  | concat =>
    exact Flow.Linear.effect_of_implements (Flow.ConcatSchedule.invoke_iff (appenders_ok p)
      (.object p.source) args SpeciesScripts.budget) h

def editing (p : Plan) : ResultCode V := (arguments p.args).bind (copy p)

theorem editing_effect (p h) : effect (editing p) h = p.run h := by
  rw [editing,SpeciesEditProperties.Plan.run]
  apply Flow.Linear.Gate.receiving (arguments_effect _ _)
  exact fun xs t => copy_effect p xs t

theorem editing_iff {p : Plan} {h t : Realm} {out : Objects.Completion V} :
    Runs machine (editing p) h out t ↔ SpeciesEditProperties.Applied p h (out,t) := by
  rw [Flow.Linear.runs_iff,editing_effect,SpeciesEditProperties.run_iff]

theorem completed_cut {p : Plan} {h t : Realm} {m} {v : V}
    (cut : p.method = .cut m) (success : Runs machine (editing p) h (.normal v) t) :
    ∃ args u task start,
      Runs machine (arguments p.args) h args u ∧
      SpeciesEdits.Prepared (ops p.ctor p.actor) u p.source m args task start ∧
      Runs machine (Flow.EditSchedule.walk (cutter p) task.script) start ⟨.normal (),t,task.script⟩ t ∧
      v = .object task.target ∧ task.script.length ≤ SpeciesScripts.budget := by
  obtain ⟨args,u,evaluated,ran⟩ := Runs.bind_iff.mp success
  rw [Flow.Linear.runs_iff,copy_effect,cut,SpeciesEdits.invoke_iff] at ran
  obtain ⟨task,start,ok,seen,eq,limit⟩ := SpeciesEdits.cut_result ran
  exact ⟨_,_,_,_,evaluated,ok,Flow.EditSchedule.forward (cutter_ok p) seen,eq,limit⟩

end JsProof.JSCert.Registered.SpeciesPropertyVM
