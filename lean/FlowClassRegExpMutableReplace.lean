import FlowClassRegExpAttributesFile
import Test262RegExpReplaceState

/-! Read flags and exec through the current closure registry. The setter
    used for lastIndex dispatches through that same registry. Method
    lookup also precedes descriptor changes that disable writing. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpReplaceState.ReplaceFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine)
open RegExpClosures (Frame)
open RegExpClosures.ClosureFlow (CallsPlan ScriptCode accessPlan accesses Implements applyPlan apply_iff)
open RegExpAttributes (initial)
open RegExpAttributes.AttributeFlow (lookup lookup_iff)
open Values (Datum)

def request (d : Datum) : CallsPlan := fun x i a =>
  Flow.ReplacementSchedule.replace (RegExpNamed.NamedFlow.methods x) (accessPlan x)
    (RegExpNamed.ops x) RegExpReplace.unboxed RegExpSubstitution.budget
    (.object i) a (.primitive d)

theorem implemented (d : Datum) : Implements (request d) (meaning d) := by
  intro x i a out t
  exact Flow.ReplacementSchedule.executed (lib := RegExpNamed.ops x)
    (RegExpNamed.NamedFlow.models x) (accesses x)

theorem string_result {x i a d v t}
    (ok : Runs machine (request d x i a) x.heap (.normal v) t) :
    ∃ text, v = .primitive (.text text) :=
  returns_text ((implemented d).mp ok)

def row : Statement → ScriptCode Unit
  | .base s => (RegExpAttributes.AttributeFlow.lookup (required s)).bind fun _ => RegExpAttributes.AttributeFlow.row s
  | .use r d goal => applyPlan .replace (request d) r goal

theorem row_iff {s x t} : Runs machine (row s) x () t ↔ Step x s t := by
  constructor
  · intro run
    cases s with
    | base =>
      obtain ⟨_,_,seen,rest⟩ := Runs.bind_iff.mp run
      obtain ⟨ok,rfl⟩ := lookup_iff.mp seen
      exact .base ok (RegExpAttributes.AttributeFlow.row_iff.mp rest)
    | use _ d => exact .use ((apply_iff (implemented d)).mp run)
  intro step
  cases step with
  | base seen ok =>
    exact .bind (lookup_iff.mpr ⟨seen,rfl⟩) (RegExpAttributes.AttributeFlow.row_iff.mpr ok)
  | use ok => exact (apply_iff (implemented _)).mpr ok

end JsProof.Test262.RegExpReplaceState.ReplaceFlow
