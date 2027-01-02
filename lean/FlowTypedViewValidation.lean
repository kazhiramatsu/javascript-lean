import FlowLinear
import ObjectTypedArray

/-! Validate an arbitrary receiver against its current slots. The
capacity observation is reached only after a successful brand read.
Invalid receivers and invalidated views both return a TypeError. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Flow.TypedValidation
open Objects.TypedArrays (Slots Observe Witness read witness validate)
open Linear (Code effect expansion trace_iff)

def enter (slots : Slots) (load : Observe) (receiver : Objects.Value) :
    Code Unit (Objects.Completion Witness) :=
  .read fun _ => match read slots receiver with
    | none => .done .typeError
    | some (id,v) => .read fun _ =>
      let view := witness load id v
      if view.outOfBounds then .done .typeError else .done (.normal view)

theorem effect_eq (slots : Slots) (load : Observe) (receiver : Objects.Value) :
    effect (enter slots load receiver) () = some (validate slots load receiver,()) := by
  rw [enter,effect,validate]
  cases read slots receiver with
  | none => rfl
  | some pair =>
    cases pair with
    | mk id v =>
      rw [effect]
      cases ok : (witness load id v).outOfBounds <;> simp only [ok] <;> rfl

theorem enter_iff {slots : Slots} {load : Observe} {receiver : Objects.Value}
    {answer : Objects.Completion Witness} :
    VM.Trace expansion (VM.start (enter slots load receiver) ())
      (VM.start (.done answer) ()) ↔ validate slots load receiver = answer := by
  rw [trace_iff,effect_eq,Option.some.injEq,Prod.mk.injEq]
  exact ⟨And.left,fun h => ⟨h,rfl⟩⟩

end JsProof.Flow.TypedValidation
