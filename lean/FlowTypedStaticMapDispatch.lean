import FlowTypedStaticMapBody
import FlowTypedStaticValuesPorts

/-! Use the callback plan at the actual Call frames of TypedArray.from.
A failed body restores the entry heap before recording an unsupported
operation. Ordinary iterator calls retain the source protocol. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticMapComposition
open TypedStaticMap
open TypedStaticValues (State Memory mapId Supported)
open Objects.TypedArrays.Static (End)
open Objects.TypedArrays (Element)
open Objects.Assign (lengthKey indexKey)
open Objects.TypedArrays.Species (number)
open TypedArrayStates (target)
open Flow.Linear (Code machine effect sequence fetch require require_iff isolate isolate_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open GeneratorMeta (V key)
open TypedArrayFactoryComposition (followed required)
variable {p : TypedStaticMap.Program} {s : Bool} {h t : Memory} {v self : V}
  {e : Element} {z : End State} {i : Nat} {args : List V}
open Flow.Linear (onBlocked resume_effect emit emit_effect)
open TypedSequencePlans (Handler Report finish Eventually run run_iff)

def fire (p : TypedStaticMap.Program) (strict : Bool) : Handler State :=
  fun fn self args =>
    if fn = mapId then
      onBlocked ((mapper p strict self args).bind fun v => .done (.normal v))
        (emit TypedStaticValues.unsupported)
    else emit (TypedStaticValues.call p.base fn self args)

theorem fire_effect (p : TypedStaticMap.Program) (s : Bool) (fn : Nat)
    (self : V) (args : List V) (h : Memory) :
    effect (fire p s fn self args) h = some (call p s fn self args h) := by
  rw [fire,call]
  by_cases isMap : fn = mapId
  · rw [ite_eq_left isMap,ite_eq_left isMap,onBlocked,effect,resume_effect,
      sequence,mapper_effect,emit_effect]
    cases TypedStaticMap.apply p s h self args with
    | none => rfl
    | some result => cases result; rfl
  · rw [ite_eq_right isMap,ite_eq_right isMap,emit_effect]

theorem dispatches (p : TypedStaticMap.Program) (s : Bool) :
    Flow.OrdinaryAccess.Dispatches machine (fire p s) (call p s) := by
  intro fn self args h result t
  rw [Flow.Linear.runs_iff,fire_effect]

theorem models (p : TypedStaticMap.Program) (s : Bool) (e : Element) :
    Flow.TypedSequence.Models (TypedStaticValuesComposition.port p.base) (ops p s e) :=
  let base := TypedStaticValuesComposition.models p.base e
  ⟨base.length,base.construct,base.put⟩

def step (p : TypedStaticMap.Program) (s : Bool) (n : Nat) (e : Element) :
    Code Unit (Report State) :=
  run (fire p s) (TypedStaticValuesComposition.port p.base)
    p.context (ops p s e) (initial p) n

theorem step_iff :
    Eventually (fun n => Trace (step p s n e) () (finish z) ()) ↔
      Objects.TypedArrays.Static.Runs p.context (ops p s e) (initial p) .start z :=
  run_iff (ops := ops p s e) (dispatches p s) (models p s e)

end JsProof.Test262.TypedStaticMapComposition
