import FlowClassDataObserve
import FlowClassIntegrityRun
import FlowClassEnumeration

/-! SetIntegrityLevel iterates own keys and renews descriptors. Key
    enumeration builds the result array before the comparison. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12500
namespace JsProof.Test262.ReflectData.DataFlow
open Objects
open Objects.Reflection (Action Method)
open DescriptorScripts (State Store V)
open Descriptors.ApplyFlow (value value_effect)
open Flow.Linear (effect sequence fetch insist emit machine effect_of_implements)
open Flow.Linear.Commands (receipt)

open Values (Text)
open Flow.Linear.Gate (allow found)

def freezeBinding (x : String) : Code Unit :=
  .read fun h => fetch (DescriptorScripts.lookup h x) fun
  | .object i => insist (ordinary h i) <|
    (Flow.Integrity.run (Flow.Integrity.methods Integrity.ordinary) i (.set .frozen)).bind fun
    | .normal true => .done ()
    | _ => .blocked "freeze failed"
  | _ => .blocked "expected an ordinary object"

theorem freeze_effect (x h) : effect (freezeBinding x) h = (freeze h x).map receipt := by
  rw [freezeBinding,effect,freeze]
  apply found
  intro obj
  cases obj with
  | object i =>
    apply allow
    intro _
    apply Flow.Linear.Gate.value
      (effect_of_implements (Flow.Integrity.run_iff (Flow.Integrity.models machine Integrity.ordinary) ..) h)
    intro out t
    cases out with
    | normal b => cases b <;> rfl
    | _ => rfl
  | _ => rfl

def compareKeys (x : String) (want : List Text) : Code Unit :=
  .read fun h => fetch (DescriptorScripts.lookup h x) fun
  | .object i => insist (ordinary h i) <|
    fetch (h.node i) fun o =>
    (Flow.Enumeration.create factory (strings o)).bind fun _ =>
    insist (decide (strings o = want.map fun units => Objects.Value.primitive (.text units))) (.done ())
  | _ => .blocked "expected an ordinary object"

theorem keys_effect (x want h) : effect (compareKeys x want) h = (keys h x want).map receipt := by
  rw [compareKeys,effect,keys]
  apply found
  intro obj
  cases obj with
  | object i =>
    apply allow
    intro _
    apply found
    intro o
    apply Flow.Linear.Gate.value (Flow.Enumeration.create_effect factory (strings o) h)
    intro _ _
    apply allow
    intro _
    rfl
  | _ => rfl

end JsProof.Test262.ReflectData.DataFlow
