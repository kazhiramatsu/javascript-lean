import FlowClassDataInvoke
import FlowClassCommandAfter

/-! Read expectations in the updated heap, including temporary primitive
    wrappers for hasOwnProperty. Binding updates require a prior reservation. -/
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

open Flow.Linear.Gate (allow found)

def compareResult (v : V) (e : DataTerm) : Code Unit :=
  (Descriptors.ApplyFlow.value e).bind fun want =>
  insist (Test262.Properties.same v want) (.done ())

theorem compared (v e h) : effect (compareResult v e) h = (expected h v e).map receipt := by
  rw [compareResult,expected]
  apply Flow.Linear.Gate.value (value_effect e h)
  intro want s
  apply allow
  intro _
  rfl

def consume (use : Use) (v : V) : Code Unit :=
  match use with
  | .discard => .done ()
  | .declare x | .assign x => .read fun h =>
    fetch (DescriptorScripts.lookup h x) fun _ => .write (DescriptorScripts.bindName h x v) (.done ())
  | .compare e => compareResult v e

theorem consumed (use v h) : effect (consume use v) h = (observe use (v,h)).map receipt := by
  cases use with
  | discard => rfl
  | declare x | assign x =>
    cases eq : DescriptorScripts.lookup h x <;> simp only [consume,effect,observe,eq] <;> rfl
  | compare e => exact compared ..

def hasOwn (base key e : DataTerm) : Code Unit :=
  (Descriptors.ApplyFlow.value base).bind fun v =>
  (Descriptors.ApplyFlow.value key).bind fun name =>
  .read fun t => fetch (DescriptorScripts.propertyKey t name) fun k =>
  let check := fun (o : Object) => compareResult (.primitive (.flag (o.own k).isSome)) e
  match v with
  | .object i => insist (ordinary t i && DescriptorScripts.extendsRoot t i t.nodes.length)
    (fetch (t.node i) check)
  | input => fetch (Assign.wrapper (fun _ => some DescriptorScripts.root) input) check

theorem own_effect (base key e h) : effect (hasOwn base key e) h = (own h base key e).map receipt := by
  rw [hasOwn,own]
  apply Flow.Linear.Gate.value (value_effect base h)
  intro v s
  apply Flow.Linear.Gate.value (value_effect key s)
  intro name t
  rw [effect]
  apply found
  intro k
  cases v with
  | object i =>
    cases ok : (ordinary t i && DescriptorScripts.extendsRoot t i t.nodes.length) with
    | false => simp only [ok]; rfl
    | true =>
      simp only [ok]
      apply found
      intro o
      exact compared ..
  | _ => apply found; intro o; exact compared ..

end JsProof.Test262.ReflectData.DataFlow
