import FlowClassStringCall
import FlowClassJoinRun
import Test262StringCallArgument

/-! The pristine array toString route calls join on the receiver. Use
    actual length, prototype property lookup and per-index text conversion. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCalls.ArgumentFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open Flow.Linear.Gate (changed)
open Flow.Linear (effect_of_implements)
open StringScripts (World State Argument)
open StringScripts.StringFlow (Code OutcomeCode V fires fire get get_effect dispatch dispatch_effect
  object basic basic_effect operand operand_effect)

def base : Flow.IndexSearch.Methods State Empty Empty where
  box _ := .blocked "join on primitive"
  get i k := .read fun h => Flow.OrdinaryAccess.get fire i k (.object i) h.nodes.length
  has i k := .read fun h =>
    (Flow.OrdinaryAccess.lookup i k h.nodes.length).bind fun d => .done (.normal d.isSome)
  convert v := match v with
    | .primitive (.number n) => .done (.normal (ArraySearch.truncate n))
    | _ => .blocked "non-numeric array length"

theorem base_models : Flow.IndexSearch.Models machine base joinOps.base := by
  constructor
  · intro v
    exact Flow.Effect.Implements.blocked _
  · intro i k h out t
    rw [base,Flow.Runs.read_iff]
    exact Flow.OrdinaryAccess.get_iff fires i k _ h.nodes.length
  · intro i k h out t
    rw [Flow.Linear.runs_iff,base,effect,sequence,effect_of_implements
      (Flow.OrdinaryAccess.lookup_iff ..)]
    change _ ↔ (search h i k h.nodes.length).map (fun hit => (.normal hit.isSome,h)) = some (out,t)
    cases search h i k h.nodes.length <;> rfl
  · intro v h out t
    rw [Flow.Linear.runs_iff]
    cases v with
    | primitive d => cases d <;> rfl
    | _ => rfl

def arrayMethods : Flow.JoinSchedule.Methods State Empty Empty :=
  ⟨base,Flow.PatternActions.codec StringScripts.codec.asText⟩

theorem array_models : Flow.JoinSchedule.Models machine arrayMethods joinOps :=
  ⟨base_models,fun v => Flow.PatternActions.codec_iff StringScripts.codec.asText v⟩

def combine (i : ObjectId) : OutcomeCode Text := .read fun h =>
  fetch (h.node i) fun o =>
    Flow.JoinSchedule.invoke arrayMethods (.object i) .undef o.properties.length

theorem combine_effect (i h) : effect (combine i) h = join h i := by
  rw [combine,effect,join]
  apply Reads.visit
  intro o
  exact effect_of_implements
    (Flow.JoinSchedule.invoke_iff array_models _ _ o.properties.length) h

def applyMethod : V → V → OutcomeCode V
  | .object 4,.object i => Flow.Coercion.transform (combine i)
      (Outcome.map (fun s => Objects.Value.primitive (.text s)))
  | fn,recv => dispatch fn recv

theorem apply_effect (fn recv args h) : effect (applyMethod fn recv) h = call h fn recv args := by
  have standard := dispatch_effect fn recv args h
  rcases fn with d|(_|(_|(_|(_|(_|id)))))|q <;> try exact standard
  rcases recv with a|j|b <;> try exact standard
  change effect (applyMethod (.object 4) (.object j)) h = call h (.object 4) (.object j) args
  rw [applyMethod,call,Flow.Coercion.transform]
  rw [sequence,combine_effect]
  cases join h j with
  | none => rfl
  | some pair => cases pair; rfl

def methods : Flow.Coercion.Methods State Empty Empty :=
  ⟨get,StringScripts.callable,fun fn recv _ => applyMethod fn recv⟩

theorem models : Flow.Coercion.Models machine methods ops.conversion := by
  refine ⟨StringScripts.StringFlow.models.get,fun _ _ => rfl,?_⟩
  intro fn recv args h out t
  rw [Flow.Linear.runs_iff,methods]
  exact (apply_effect fn recv args h) ▸ Iff.rfl

end JsProof.Test262.StringCalls.ArgumentFlow
