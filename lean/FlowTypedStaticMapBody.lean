import FlowTypedSequenceCall
import FlowTypedSequencePush
import Test262TypedStaticMap

/-! The callback receives exactly two arguments. Establish its this
binding, capture the report and push it before returning the mapped
value. An unsupported action cannot commit a partial report. -/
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
variable {p : TypedStaticMap.Program} {s : Bool} {h t : Memory} {v self : V}
  {e : Element} {z : End State} {i : Nat} {args : List V}
open Flow.Linear (continue_eq emit emit_effect resume)
open TypedSequencePlans (push push_store)

def bindThis (strict : Bool) (self : V) : Code Memory V :=
  if strict then .done self
  else match self with
  | .object _ => .done self
  | .primitive .undef | .primitive .null => .done (.object globalId)
  | _ => .blocked "boxing not enabled"

theorem bind_effect (s : Bool) (self : V) (h : Memory) :
    effect (bindThis s self) h = Objects.ArrayCallback.bindThis noBox globalId s h self := by
  cases s with
  | true => rfl
  | false =>
    cases self with
    | primitive d => cases d <;> rfl
    | _ => rfl

def mapper (p : TypedStaticMap.Program) (strict : Bool) (self : V) : List V → Code Memory V
  | [x,k] =>
    (bindThis strict self).bind fun bound =>
      (emit (fun h => p.body.capture h bound x k [x,k])).bind fun report =>
        (push resultId [report]).bind fun _ => .read fun t =>
          .write (record t bound [x,k]) (.done (Answer.out x p.answer))
  | _ => .blocked "mapper argument count"

theorem mapper_effect (p : TypedStaticMap.Program) (s : Bool) (self : V)
    (args : List V) (h : Memory) :
    effect (mapper p s self args) h = TypedStaticMap.apply p s h self args := by
  cases args with
  | nil => rfl
  | cons x tail =>
    cases tail with
    | nil => rfl
    | cons k rest =>
      cases rest with
      | cons => rfl
      | nil =>
        rw [mapper,sequence,bind_effect]
        unfold TypedStaticMap.apply
        apply continue_eq
        rintro ⟨bound,a⟩
        rw [sequence,emit_effect]
        dsimp only
        cases pair : p.body.capture a bound x k [x,k] with
        | mk item b =>
          change effect ((push resultId [item]).bind fun _ => .read fun t =>
            .write (record t bound [x,k]) (.done (Answer.out x p.answer))) b = _
          rw [resume,push_store]
          exact continue_eq fun _ => rfl

theorem mapper_iff :
    Trace (mapper p s self args) h v t ↔ TypedStaticMap.apply p s h self args = some (v,t) := by
  rw [Trace,Flow.Linear.trace_iff,mapper_effect]

end JsProof.Test262.TypedStaticMapComposition
