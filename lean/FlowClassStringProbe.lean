import FlowClassStringPlanTrace
import FlowClassStringCall
import FlowClassConfirm
import Test262StringScripts

/-! IsRegExp on the closed string-script realm. An inherited or own
    @@match is read before applying ToBoolean. An undefined result falls
    back to the internal slot test in the getter's post-state. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringScripts.StringFlow
open Objects
open Flow.Linear (effect sequence fetch insist machine emit expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open PrimitiveHome (key)
variable {M : Type} {lib : Library M} {m : Flow.StringPlan.Methods State}

def probe (branded : World → ObjectId → Bool) : V → OutcomeCode Bool
  | .object i => Flow.ObjectEffect.next (get i matchKey) fun v =>
    .read fun h => .done (.normal (if v = .undef then branded h i
      else Objects.Properties.truthy v))
  | _ => .done (.normal false)

theorem probe_effect (branded v h) :
    effect (probe branded v) h = isRegExp branded h v := by
  cases v with
  | object i =>
    rw [probe,Flow.ObjectEffect.next,sequence,get_effect,isRegExp]
    cases lookup h i matchKey with
    | none => rfl
    | some pair =>
      rcases pair with ⟨(_|_|_),t⟩ <;> rfl
  | _ => rfl

def standard (branded : World → ObjectId → Bool) : Flow.StringPlan.Methods State :=
  ⟨methods,probe branded⟩

theorem standard_models (branded) :
    Flow.StringPlan.Models (standard branded)
      {operations with isRegExp := isRegExp branded} := by
  refine ⟨models,?_⟩
  intro v h out t
  rw [Flow.Linear.runs_iff]
  exact (probe_effect branded v h) ▸ Iff.rfl

def plain := standard (fun _ _ => false)

theorem plain_models : Flow.StringPlan.Models plain operations :=
  standard_models (fun _ _ => false)

theorem after_match {branded i h e t} (failed :
    Get getter h i matchKey (.object i) 3 (.throwValue e,t)) :
    Flow.Runs machine (probe branded (.object i)) h (.throwValue e) t := by
  rw [Flow.Linear.runs_iff,probe_effect]
  exact match_throws branded failed

end JsProof.Test262.StringScripts.StringFlow
