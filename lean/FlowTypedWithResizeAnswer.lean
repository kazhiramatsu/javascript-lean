import FlowTypedWithResizeDraft
import FlowTypedWithResizeCall
import FlowTypedViewValidation

/-! Distinguish index rejection before copying, ordinary completion
and a propagated conversion error after allocation. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWithResizeComposition
open TypedWithResize
open TypedArrayFamily (Factory Features)
open TypedArrayIndex (Snapshot)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes Admits Update replay)
open TypedArrayStates (targetId bufferId target)
open TypedTracking (Shape snap layout witness)
open TypedSetGate (isBig)
open GeneratorMeta (V)
open Flow.Linear (Code effect require)
open Flow.TypedRanges (Decision)
open DataViewFlow (Trace)
variable {a : TypedWithResize.Profile} {p : TypedWithResize.Program} {q : Decision}
  {e : Element} {le : Bool} {mem : Bytes} {log : Objects.DataViews.History}
open TypedWithComposition (Produced produced_iff)
open TypedRangeComposition (Linked linked_iff)
variable {src : Snapshot}

inductive Answer (a : TypedWithResize.Profile) (p : TypedWithResize.Program)
    (e : Element) (src : Snapshot) : Decision → Prop where
  | outside : p.result = .rangeError → Answer a p e src .range
  | success {ys : ByteConversions.Column} {k : Nat} :
    expected e p.result = some ys → Produced src p.shape.count k p.replacement ys →
    Answer a p e src (.copy p.shape.count k p.replacement)
  | propagated :
    a = .draft → p.result = .typeError → p.shape.count = 3 →
    Stopped src p.replacement → (∀ ys, ¬Produced src 3 0 p.replacement ys) →
    Answer a p e src (.copy p.shape.count 0 p.replacement)

theorem answer_iff : Answer a p e src q ↔ Conclusion a p e src q := by
  constructor
  · intro result
    cases result with
    | outside range => exact .outside range
    | success values copy => exact .success values (produced_iff.mp copy)
    | propagated edition err count stopped no =>
      exact .propagated edition err count (stopped_iff.mp stopped)
        (fun ys ok => no ys (produced_iff.mpr ok))
  · intro result
    cases result with
    | outside range => exact .outside range
    | success values copy => exact .success values (produced_iff.mpr copy)
    | propagated edition err count stopped no =>
      exact .propagated edition err count (stopped_iff.mpr stopped)
        (fun ys ok => no ys (produced_iff.mp ok))

def Run (a : TypedWithResize.Profile) (p : TypedWithResize.Program) (q : Decision)
    (e : Element) (le : Bool) (mem : Bytes) :=
  let cap := Objects.TypedArrays.Capacity.live (p.shape.count*e.bytes)
  let t := (layout e).store cap
  let post := p.shape.post e mem
  Changed p.shape e le mem ∧
  Linked "with" TypedWith.method (layout e) cap ∧
  Trace (Flow.TypedValidation.enter t.slots t.load target) () (.normal (witness e p.shape.count)) () ∧
  (current p initial = (witness e p.shape.count).length ∧
    current p (resized p initial) = (witness e p.shape.next).length) ∧
  (post.size = p.shape.next*e.bytes ∧ post.maximum = p.shape.maximum*e.bytes) ∧
  Answer a p e (snap e p.shape.next le post.data) q

theorem run_iff : Run a p q e le mem ↔ TypedWithResize.Run a p q e le mem := by
  constructor
  · rintro ⟨block,member,check,binding,size,answer⟩
    exact ⟨changed_iff.mp block,linked_iff.mp member,Flow.TypedValidation.enter_iff.mp check,
      binding,size,answer_iff.mp answer⟩
  · intro old
    exact ⟨changed_iff.mpr old.physical,linked_iff.mpr old.method,
      Flow.TypedValidation.enter_iff.mpr old.validated,old.binding,old.buffer,answer_iff.mpr old.answer⟩

end JsProof.Test262.TypedWithResizeComposition
