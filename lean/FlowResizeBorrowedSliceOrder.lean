import FlowResizeBorrowedSliceInvoke
import FlowTypedResizeBlock
import FlowTypedResizeMemory
import Test262IteratorResizeSliceEffects

/-! Read length in the entry heap. Allocate in the heap after the
coercion of start or end, using the original length. The subsequent
copy probes the current image even when its extent has changed. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.BorrowedSlice
open Flow.Linear (Code machine)
open Flow (Runs)
open DataViewFlow (Trace)
open IteratorResizeCallback (Memory)
open IteratorResize (Buffer Region Image owner extent span)
open GeneratorMeta (V num)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.Assign (lengthKey indexKey)
open TypedArrayResize (format)
open Flow.Linear (effect fetch require isolate)
open Values (Datum)
variable {a : Slice} {big le : Bool} {e : Element} {s : Buffer} {h t : Memory}
  {b after : Block} {i j k n : Nat} {args : List V}
open IteratorResizeSlice (reset)
open IteratorSearch (argument start update)
open TypedResizeComposition (snapshot snapshot_iff adjust adjust_iff)
abbrev Scenario := IteratorResizeSlice.Case
abbrev Check := IteratorResizeSlice.Query
variable {c : Scenario} {q : Check} {qs : List Check}
open Flow.Linear (effect_of_implements)

def Captured (c : Scenario) (e : Element) (s : Buffer) (h : Memory) (b : Block) (q : Check) :=
  let m := methods (c.input s) (format e).big
  let len := (c.region.record e b).length.getD 0
  effect (Flow.EditSchedule.cut m q.cut) (reset h) =
    effect (Flow.EditSchedule.allocate m q.cut owner len (q.startPos c.edit) (q.endPos c.edit))
      (update (reset h))

theorem captured_iff :
    Captured c e s h b q ↔ IteratorResizeSlice.Captured c e s h b q := by
  unfold Captured
  dsimp only
  have model := models (c.input s) (format e).big
  rw [effect_of_implements (Flow.EditSchedule.cut_iff model _),
    effect_of_implements (Flow.EditSchedule.allocate_iff model _ _ _ _ _)]
  exact Iff.rfl

structure Step (c : Scenario) (e : Element) (le : Bool) (s : Buffer)
    (h : Memory) (b : Block) (q : Check) (t : Memory) (after : Block) : Prop where
  original : Trace (snapshot e le s b) () () ()
  measured : Measured (c.input s) e b (reset h)
  converted : Trace (ResizeAt.primitive c.edit (.object argument)) (reset h)
    (.normal (.primitive (.number c.edit.value))) (update (reset h))
  order : Captured c e s h b q
  index : Objects.DataViews.toIndex (.ofNat (c.edit.size*e.bytes)) = .ok (c.edit.size*e.bytes)
  resized : Trace (adjust 0 (c.edit.size*e.bytes) true) b true after
  retained : Trace (snapshot e le (s.after c.edit.size) after) () () ()
  reads : ∀ u : Memory, u.extra.resized = true → ∀ k, k < Objects.Arrays.maxLength →
    Probe (c.input s) e le after u k
  result : ∃ i, Trace (invoke (c.input s) (format e).big q.args q.want) h i t

theorem step_iff : Step c e le s h b q t after ↔
    IteratorResizeSlice.Step c e le s h b q t after := by
  constructor
  · intro done
    have img := snapshot_iff.mp done.original
    obtain ⟨i,ran⟩ := done.result
    exact ⟨img,measured_iff.mp done.measured,ResizeAt.primitive_iff.mp done.converted,
      captured_iff.mp done.order,done.index,adjust_iff.mp done.resized,snapshot_iff.mp done.retained,
      fun u changed k small => probe_iff.mp (done.reads u changed k small),i,
      (invoked_iff img).mp ran⟩
  · intro done
    obtain ⟨i,ran⟩ := done.result
    exact ⟨snapshot_iff.mpr done.original,measured_iff.mpr done.length,
      ResizeAt.primitive_iff.mpr done.converted,captured_iff.mpr done.order,done.index,
      adjust_iff.mpr done.resized,snapshot_iff.mpr done.retained,
      fun u changed k small => probe_iff.mpr (done.reads u changed k small),i,
      (invoked_iff done.original).mpr ran⟩

end JsProof.Test262.BorrowedSlice
