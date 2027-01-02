import FlowClassRegExpTemplateArray

/-! Convert each flag read into a fresh RegExp, run its assertions and resume
    the cursor with the resulting heap. No constructor runs for the done result. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpTemplate.TemplateFlow
open Objects
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.Linear (effect sequence machine fetch expectTrue Confirms isolate)
open Values (Text)
open StringScripts (State World)
open StringScripts.StringFlow (V Code OutcomeCode fire fires allocate)
open RegExpMatch.AccessFlow (check_effect checked resolves assign)
open RegExpModifier.ModifierFlow (write_effect pending)
open RegExpModifier.CompileFlow (beginSyntax begin_effect)
open Objects.Iteration
open RegExpDot (owner layout)
open StringScripts (proto)
open Flow.IndexedLoop (walk)

def nextBody (s : Text) (body : Frame → Code Unit) : Flow.IndexedLoop.Body State
  | .primitive (.text f) => (instantiate false s f).bind body
  | _ => .blocked "expected flags string"

theorem iterated_iff {body : Frame → Code Unit} {P : Frame → World → World → Prop}
    (impl : ∀ {x h t}, Runs machine (body x) h () t ↔ P x h t) {s fs w z} :
    Runs machine (walk layout (nextBody s body) (values fs)) w () z ↔ Iterated s P fs w z := by
  induction fs generalizing w with
  | nil =>
    change Runs machine (walk layout (nextBody s body) []) w () z ↔ _
    rw [Flow.IndexedLoop.nil]
    exact ⟨fun ⟨_,next,last⟩ => .done next last,
      fun done => by cases done with | done next last => exact ⟨_,next,last⟩⟩
  | cons f fs ih =>
    change Runs machine (walk layout (nextBody s body) (text f :: values fs)) w () z ↔ _
    rw [Flow.IndexedLoop.cons]
    constructor
    · rintro ⟨_,_,_,next,active,doneBody,tail⟩
      obtain ⟨_,_,made,performed⟩ := Runs.bind_iff.mp doneBody
      exact .next next active (created_iff.mp made) (impl.mp performed) (ih.mp tail)
    intro seen
    cases seen with
    | next next active made performed tail =>
      exact ⟨_,_,_,next,active,.bind (created_iff.mpr made) (impl.mpr performed),ih.mpr tail⟩

end JsProof.Test262.RegExpTemplate.TemplateFlow
