import FlowClassBoxing
import FlowClassBoxFunctions
import Test262ObjectBox

/-! The Object constructor and Object.prototype.valueOf share the same
    VM plan for conversion. The event is recorded in the post-conversion
    world, including when a nullish receiver causes a TypeError. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ObjectBox.BoxFlow
open Objects
open GeneratorMeta (V key str num flag)
open Flow.Linear (effect machine sequence fetch insist emit)
open Flow.Linear.Commands (receipt)

def note (e : Event) : Code Unit :=
  .read fun h => .write (ObjectBox.record h e) (.done ())

def conversion (mode : Boxing.Mode) (v : V) : Code (Objects.Completion ObjectId) :=
  (Flow.ObjectWrapper.compile realm mode v).bind fun answer =>
    (note (.convert mode v answer.1)).bind fun _ => .done answer.1

theorem converted (mode v h) :
    effect (conversion mode v) h = convert h mode v := by
  rw [conversion,sequence,Flow.ObjectWrapper.compiled,convert]
  cases Boxing.run realm h mode v <;> rfl

theorem conversion_iff {mode v h result t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (conversion mode v) h)
      (Flow.VM.start (.done result) t) ↔ Converted h mode v result t := by
  rw [Flow.Linear.trace_iff,converted,convert_iff]

def applyBox (mode : Boxing.Mode) (v : V) : Code V :=
  (conversion mode v).bind fun
    | .normal id => .done (.object id)
    | _ => .blocked "expected successful conversion"

theorem apply_effect (mode v h) :
    effect (applyBox mode v) h = applyObject h mode v := by
  rw [applyBox,sequence,converted,applyObject]
  cases convert h mode v with
  | none => rfl
  | some pair => rcases pair with ⟨_|_|_,_⟩ <;> rfl

theorem applied {mode v h x t} :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (applyBox mode v) h)
      (Flow.VM.start (.done x) t) ↔ Applied h mode v x t := by
  rw [Flow.Linear.trace_iff,apply_effect,apply_iff]

theorem nullish {h : World} {v : V} (fail : v = .undef ∨ v = .primitive .null) :
    Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (conversion .valueOf v) h)
      (Flow.VM.start (.done .typeError) (ObjectBox.record h (.convert .valueOf v .typeError))) := by
  rw [Flow.Linear.trace_iff,converted,convert,(Boxing.nullish realm h fail).2.2]
  rfl

end JsProof.Test262.ObjectBox.BoxFlow
