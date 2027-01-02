import FlowClassPrototypeSet
import FlowClassLinearFallback
import FlowClassOrdinarySet
import Test262TypedRABPrototype

/-! The Annex B setter ignores non-prototype values, maps a denied
object update to a TypeError, and propagates abrupt trap completion.
Only the profile's concrete dispatcher substitutes an error when an
operation cannot be executed. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Test262.ResizePrototype
open Objects (Heap strictResult)
open Objects.Prototypes (legacySetter decode)
open Objects.Proxies (Hooks inert)
open Flow.Effect (Implements)
open Flow.PrototypeGraph (Methods Matches strict internal internal_iff silent silent_iff)
open Flow.OrdinaryAccess (Dispatches Dispatcher)
open Flow.Linear (machine onBlocked)
variable {S Q R : Type} {sys : Flow.System (Heap S) Q R}
  {m : Methods S Q R} {hooks : Hooks S}

def legacy (hooks : Hooks S) (m : Methods S Q R)
    (target proposal : Objects.Value) : Flow.ObjectEffect.Code S Q R Objects.Value :=
  match target,decode proposal with
  | .primitive .undef,_ | .primitive .null,_ => .done .typeError
  | .object i,some proto => strict .undef (internal hooks m i proto)
  | _,_ => .done (.normal .undef)

theorem legacy_iff (ok : Matches sys m hooks) (target proposal) :
    Implements sys (legacy hooks m target proposal)
      (fun h => legacySetter hooks h target proposal) := by
  intro h result t
  dsimp only [legacy,legacySetter]
  cases target with
  | object i =>
    cases decode proposal with
    | some proto => exact Flow.ObjectEffect.map (internal_iff ok i proto) (strictResult .undef)
    | none => exact Implements.done _
  | primitive d => cases d <;> exact Implements.done _
  | symbol => exact Implements.done _

def dispatch : Dispatcher Unit Empty Empty
  | 6,self,[value] => onBlocked (legacy inert silent self value) (.done .typeError)
  | _,_,_ => .done .typeError

theorem dispatches : Dispatches machine dispatch TypedRABPrototype.call := by
  intro f self args h out t
  rw [Flow.Linear.runs_iff]
  rcases f with _ | (_ | (_ | (_ | (_ | (_ | (_ | _)))))) <;> try rfl
  rcases args with _ | ⟨v,_ | _⟩ <;> try rfl
  change Flow.Linear.effect (onBlocked (legacy inert silent self v)
    (.done .typeError)) h = some (out,t) ↔
    some ((legacySetter inert h self v).getD (.typeError,h)) = some (out,t)
  rw [onBlocked,Flow.Linear.effect,Flow.Linear.resume_effect,
    Flow.Linear.effect_of_implements (legacy_iff silent_iff _ _)]
  cases legacySetter inert h self v <;> rfl

end JsProof.Test262.ResizePrototype
