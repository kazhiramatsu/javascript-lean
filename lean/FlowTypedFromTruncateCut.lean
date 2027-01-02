import FlowTypedFromTruncateLength
import FlowTypedStaticEditConvert
import Test262TypedFromTruncate

/-! The middle value's conversion truncates the original ordinary
array, after IteratorToList has captured all three values. The write
and its resulting heap are both used by the conversion's caller. -/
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

def cut (p : TypedFromTruncate.Program) : Code Memory (Objects.Completion V) :=
  .read fun h =>
    (Flow.ArrayLengthWrite.set (Flow.Coercion.methods setter.numbers.conversion)
      setter src (number p.truncate)).bind fun
      | .normal true => .read fun t =>
        require (t.nodes.length = h.nodes.length) <|
          .write (emit t (.edited (some p.truncate))) (.done (.normal (number p.middle)))
      | _ => .blocked "array length update failed"

theorem cut_effect (p : TypedFromTruncate.Program) (h : Memory) :
    effect (cut p) h = TypedFromTruncate.cut p h := by
  rw [cut,effect,sequence,Flow.ArrayLengthWrite.set_effect (Flow.Coercion.models machine _),
    TypedFromTruncate.cut]
  apply Flow.Linear.continue_eq
  rintro ⟨answer,t⟩
  cases answer with
  | normal yes =>
    cases yes with
    | false => rfl
    | true =>
      dsimp only
      rw [effect,require]
      by_cases stable : t.nodes.length = h.nodes.length
      · rw [ite_eq_left stable,decide_eq_true stable]; rfl
      · rw [ite_eq_right stable,decide_eq_false stable]; rfl
  | _ => rfl

def fire (p : TypedFromTruncate.Program) : Handler State := fun f self args =>
  if f = fn ∧ self = .object box ∧ args = [] then
    onBlocked (cut p) (Flow.Linear.emit unsupported)
  else Flow.Linear.emit unsupported

theorem dispatches (p : TypedFromTruncate.Program) :
    Flow.OrdinaryAccess.Dispatches machine (fire p) (call p) := by
  intro f self args h r t
  rw [Flow.Linear.runs_iff,fire]
  change _ ↔ some (call p f self args h) = some (r,t)
  rw [call]
  by_cases valid : f = fn ∧ self = .object box ∧ args = []
  · rw [ite_eq_left valid,ite_eq_left valid,onBlocked,effect,resume_effect,cut_effect,
      Flow.Linear.emit_effect]
    cases TypedFromTruncate.cut p h <;> rfl
  · rw [ite_eq_right valid,ite_eq_right valid,Flow.Linear.emit_effect]

def hooks (p : TypedFromTruncate.Program) :=
  TypedStaticEditComposition.methods (fire p) (methods p).callable

theorem hooks_ok (p : TypedFromTruncate.Program) :
    Flow.Coercion.Models machine (hooks p) (methods p) :=
  TypedStaticEditComposition.models (dispatches p) (methods p).callable

end JsProof.Test262.TypedFromTruncateComposition
