import FlowTypedFromTruncateCut
import FlowTypedCtorProtoView
import FlowTypedFromEditMap

/-! Construct the destination via the ordinary new-target prototype
lookup, view allocation and buffer allocation. Each write obtains the
destination layout from the heap at that step. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedFromTruncateComposition
open TypedFromTruncate
open TypedFromEdit (Memory State emit unsupported)
open TypedStaticGate.Id (src typed fromFn arrayProto)
open Objects.TypedArrays.Static (End)
open Objects.TypedArrays.Species (number)
open Flow.Linear (Code machine effect sequence fetch require onBlocked resume_effect)
open DataViewFlow (Trace)
open GeneratorMeta (V key)
open TypedSequencePlans (Handler)
variable {h t : Memory} {p : TypedFromTruncate.Program} {le : Bool} {z : End State}
open Flow.Linear (effect_of_implements)
open TypedIntrinsic (dispatch)

def construct (id : Nat) (args : List V) : Code Memory (Objects.Completion V) :=
  require (id = typed ∧ args = [number 3]) <| .read fun h =>
    (Flow.ConstructorLookup.construct (dispatch (ctorOps h).calls) (ctorOps h)
      .int32 fallback (some id) (.count 3)).bind fun
      | .normal w => .read fun t =>
        require (w = record t) <| .write (made t args) (.done (.normal (.object (target t))))
      | _ => .blocked "view creation failed"

theorem construct_effect (id : Nat) (args : List V) (h : Memory) :
    effect (construct id args) h = TypedFromTruncate.construct h id args := by
  rw [construct,TypedFromTruncate.construct,require]
  by_cases known : id = typed ∧ args = [number 3]
  · rw [ite_eq_left known,decide_eq_true known,effect,sequence,
      effect_of_implements (Flow.ConstructorLookup.construct_iff
        (op:=ctorOps h) (TypedIntrinsic.dispatches (ctorOps h).calls) _ _ _ _)]
    apply Flow.Linear.continue_eq
    rintro ⟨answer,t⟩
    cases answer with
    | normal w =>
      dsimp only
      rw [effect,require]
      by_cases fresh : w = record t
      · rw [ite_eq_left fresh,decide_eq_true fresh]; rfl
      · rw [ite_eq_right fresh,decide_eq_false fresh]; rfl
    | _ => rfl
  · rw [ite_eq_right known,decide_eq_false known]; rfl

def port (p : TypedFromTruncate.Program) (le : Bool) : Flow.TypedSequence.Port State where
  length _ := .blocked "iterable source"
  construct := construct
  put id i v := .read fun h =>
    TypedStaticEditComposition.put (hooks p) (layout le h) id i v

theorem models (p : TypedFromTruncate.Program) (le : Bool) :
    Flow.TypedSequence.Models (port p le) (ops p le) :=
  ⟨fun _ _ => rfl,construct_effect,fun id i v h =>
    TypedStaticEditComposition.put_effect (hooks_ok p) (layout le h) id i v h⟩

def Called (p : TypedFromTruncate.Program) (le : Bool) (z : End State) :=
  TypedSequencePlans.Eventually fun n =>
    Trace (TypedSequencePlans.run (TypedFromEditComposition.fire q le)
      (port p le) context (ops p le) (initial p) n) () (TypedSequencePlans.finish z) ()

theorem called_iff : Called p le z ↔
    Objects.TypedArrays.Static.Runs context (ops p le) (initial p) .start z :=
  TypedSequencePlans.run_iff (TypedFromEditComposition.dispatches q le) (models p le)

end JsProof.Test262.TypedFromTruncateComposition
