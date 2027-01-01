import FlowClassStringProtocolRun
import FlowClassStringArguments
import FlowClassStringProbe
import FlowClassBoxing
import Test262StringSplit

/-! The subject uses its primitive prototype for method lookup.
    The separate @@split lookup allocates a temporary wrapper for a
    primitive pattern and still passes the primitive as receiver. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringSplit.SplitFlow
open Objects
open Flow.Linear (effect sequence fetch insist machine emit expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open PrimitiveHome (key)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V OutcomeCode get get_effect fire fires allocate)
open Flow.Linear (effect_of_implements)
open StringCalls.ArgumentFlow (input input_effect asText asText_effect)
open Flow.StringProtocol (getV_iff)

def valueAt (i : ObjectId) (k : Key) (v : V) : OutcomeCode V :=
  Flow.OrdinaryAccess.get fire i k v 3

theorem valueAt_effect (i k v h) :
    effect (valueAt i k v) h = Objects.get getter h i k v 3 :=
  effect_of_implements (Flow.OrdinaryAccess.get_iff fires i k v 3) h

def load (r : V) (k : Key) : OutcomeCode V :=
  let base := match r with
    | .object i => some i
    | _ => StringScripts.wrapperPrototype r
  fetch base fun i => valueAt i k r

theorem load_effect (r k h) :
    effect (load r k) h = StringSplit.lookup h r k := by
  cases r with
  | object => exact valueAt_effect ..
  | symbol => exact valueAt_effect ..
  | primitive d =>
    dsimp only [load,StringSplit.lookup]
    apply Reads.visit
    intro i
    exact valueAt_effect i k _ h

theorem lookup_iff {r k h v t} :
    StringSplit.lookup h r k = some (.normal v,t) ↔ Lookup h k v r t := by
  refine ⟨looked,?_⟩
  intro ok
  cases ok with
  | object seen => exact Objects.get_iff.mp seen
  | primitive box seen =>
    cases r with
    | object => cases box
    | symbol | primitive =>
      dsimp only [StringSplit.lookup]
      rw [box]
      exact Objects.get_iff.mp seen

def primitive (v : V) (k : Key) : OutcomeCode V :=
  (Flow.ObjectWrapper.compile StringEdition.boxing .valueOf v).bind fun
  | (.normal i,_) => valueAt i k v
  | _ => .blocked "failed primitive boxing"

theorem primitive_effect (v k h) :
    effect (primitive v k) h = primitiveGet h v k := by
  rw [primitive,sequence,Flow.ObjectWrapper.compiled,primitiveGet]
  cases Boxing.run StringEdition.boxing h .valueOf v with
  | none => rfl
  | some box =>
    rcases box with ⟨(i|_|_),u,_⟩ <;> try rfl
    exact valueAt_effect i k v u

def methods : Flow.StringProtocol.Methods State :=
  ⟨⟨StringCalls.ArgumentFlow.methods,StringScripts.StringFlow.plain.regexp⟩,primitive⟩

theorem models : Flow.StringProtocol.Models methods dispatch := by
  refine ⟨⟨StringCalls.ArgumentFlow.models,StringScripts.StringFlow.plain_models.probe⟩,?_⟩
  intro v k h result t
  rw [Flow.Linear.runs_iff]
  exact (primitive_effect v k h) ▸ Iff.rfl

end JsProof.Test262.StringSplit.SplitFlow
