import FlowTypedStaticEditConvert
import FlowTypedFromEditPorts
import Test262TypedOfEdit

/-! The two coercion objects can resize the array in opposite
directions. A normal valueOf returns a number after editing the view,
and a failed edit records the original unsupported-operation marker. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOfEditComposition
open TypedOfEdit
open TypedStaticEdit (Image)
open TypedFromEdit (Memory State emit unsupported)
open TypedFromEditComposition (edit edit_effect)
open Objects.TypedArrays.Static (End)
open Objects.TypedArrays.Species (number)
open Flow.Linear (Code machine effect sequence fetch require onBlocked resume_effect)
open DataViewFlow (Trace)
open GeneratorMeta (V key)
open TypedSequencePlans (Handler)
variable {h t : Memory} {p : TypedOfEdit.Program} {le : Bool} {z : End State}

def change (e : TypedOfEdit.Effect) : Code Memory (Objects.Completion V) :=
  .read fun h => edit h.extra.dest (some e.size) fun a =>
    .write (emit {h with extra:={h.extra with dest:=a}} (.edited (some e.size)))
      (.done (.normal (number e.value)))

theorem change_effect (e : TypedOfEdit.Effect) (h : Memory) :
    effect (change e) h = TypedOfEdit.change e h := by
  rw [change,effect,edit_effect,TypedOfEdit.change]
  apply Flow.Linear.continue_eq
  intro a; rfl

def invoke (e : TypedOfEdit.Effect) :=
  onBlocked (change e) (Flow.Linear.emit unsupported)

theorem invoke_effect (e : TypedOfEdit.Effect) (h : Memory) :
    effect (invoke e) h = some ((TypedOfEdit.change e h).getD (unsupported h)) := by
  rw [invoke,onBlocked,effect,resume_effect,change_effect,Flow.Linear.emit_effect]
  cases TypedOfEdit.change e h <;> rfl

def fire (p : TypedOfEdit.Program) : Handler State := fun fn self args =>
  if fn = firstFn ∧ self = .object one ∧ args = [] then invoke p.first
  else if fn = secondFn ∧ self = .object two ∧ args = [] then invoke p.second
  else Flow.Linear.emit unsupported

theorem dispatches (p : TypedOfEdit.Program) :
    Flow.OrdinaryAccess.Dispatches machine (fire p) (callback p) := by
  intro fn self args h r t
  rw [Flow.Linear.runs_iff,fire]
  change _ ↔ some (callback p fn self args h) = some (r,t)
  rw [callback]
  by_cases a : fn = firstFn ∧ self = .object one ∧ args = []
  · rw [ite_eq_left a,ite_eq_left a,invoke_effect]
  rw [ite_eq_right a,ite_eq_right a]
  by_cases b : fn = secondFn ∧ self = .object two ∧ args = []
  · rw [ite_eq_left b,ite_eq_left b,invoke_effect]
  rw [ite_eq_right b,ite_eq_right b,Flow.Linear.emit_effect]

def hooks (p : TypedOfEdit.Program) :=
  TypedStaticEditComposition.methods (fire p) (methods p).callable

theorem hooks_ok (p : TypedOfEdit.Program) :
    Flow.Coercion.Models machine (hooks p) (methods p) :=
  TypedStaticEditComposition.models (dispatches p) (methods p).callable

def port (p : TypedOfEdit.Program) (le : Bool) : Flow.TypedSequence.Port State :=
  { TypedFromEditComposition.port q le with
    put := TypedStaticEditComposition.put (hooks p) (q.layout le) }

theorem models (p : TypedOfEdit.Program) (le : Bool) :
    Flow.TypedSequence.Models (port p le) (ops p le) :=
  let base := TypedFromEditComposition.models q le
  ⟨base.length,base.construct,TypedStaticEditComposition.put_effect (hooks_ok p) (q.layout le)⟩

end JsProof.Test262.TypedOfEditComposition
