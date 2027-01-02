import FlowClassRegExpAccess
import FlowClassStringCreationObserve
import Test262StringMutation

/-! The constructor and its prototype are resolved at each access.
    A local alias reads the original binding, even after reassignment. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringMutation.MutationFlow
open Objects
open Flow.Linear (effect sequence machine expectTrue Confirms fetch insist effect_of_implements)
open Flow.Linear.Gate (receiving allowed allow given found)
open Flow.Linear.Commands (receipt)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V OutcomeCode fire fires)
open RegExpMatch.AccessFlow (load load_effect)
open StringCreation.CreationFlow (verify verify_effect)
open PrimitiveHome (key)
open StringCalls (remember)

def resolve : Source → Code V
  | .string => load 36 (key "String")
  | .objectPrototype => .done (.object 0)
  | .prototype => (load 36 (key "String")).bind fun
    | .object i => load i (key "prototype")
    | _ => .blocked "missing String constructor"
  | .localName n => .read fun h => fetch (h.extra.read n) .done

theorem resolve_effect (base h) : effect (resolve base) h = reference h base := by
  cases base with
  | string => exact load_effect ..
  | objectPrototype => rfl
  | prototype =>
    rw [resolve,reference]
    apply receiving (load_effect ..)
    intro fn t
    cases fn <;> try rfl
    exact load_effect ..
  | localName n =>
    rw [resolve,effect,reference]
    cases h.extra.read n <;> rfl

def requireObject (p : Source) : Code ObjectId :=
  (resolve p).bind fun
  | .object i => .done i
  | _ => .blocked "expected an object"

theorem object_iff {p i h t} : Flow.Runs machine (requireObject p) h i t ↔
    reference h p = some (.object i,t) := by
  rw [requireObject,Flow.Linear.joined]
  constructor
  · rintro ⟨(_|id|_),u,read,done⟩ <;> cases done
    exact (resolve_effect ..).symm.trans read
  intro read
  exact ⟨.object i,t,(resolve_effect ..).trans read,.done⟩

def assign (i : ObjectId) (k : Key) (v : V) := RegExpMatch.AccessFlow.assign i k v

theorem assign_iff {i k v h t} : Flow.Runs machine (assign i k v) h () t ↔
    Objects.Set getter h i k v (.object i) 3 (.normal true,t) :=
  (Flow.Linear.Commands.exact_run (RegExpMatch.AccessFlow.assign_effect ..)).trans
    RegExpMatch.AccessFlow.assigned

end JsProof.Test262.StringMutation.MutationFlow
