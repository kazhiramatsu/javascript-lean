import FlowResizeFillCast

/-! Separate invalidation before ValidateTypedArray from invalidation
during conversion of an argument after validation. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeFill
open IteratorResize (Buffer Region span extent)
open Objects.TypedArrays (Witness Element)
open Objects.TypedArrays.Window (Span)
open Objects.DataViews (Bytes zeros)
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
open TypedRABFill (Scenario fixed initial bigBranch)
open TypedResizeComposition (snapshot snapshot_iff)
open IteratorStable (empty)
open IteratorSearch (start)
open IteratorResizeCallback (Memory shape)
open TypedArrayResize (format)
open GeneratorMeta (num)
variable {e : Element} {le big d : Bool} {r : Scenario} {b : Block}
open Objects.TypedArrays

def capacity (r : Scenario) (h : Memory) :=
  fixed.length (if h.extra.resized then r.change.size else 4)

def prepare (r : Scenario) (big : Bool) :=
  ResizeRanges.prepare (capacity r) r.change big (r.request big)

def convert (r : Scenario) (big : Bool) :=
  Flow.TypedRanges.convert (ResizeRanges.port (capacity r) r.change big) 4 (r.request big)

theorem prepare_iff {h : Memory} :
    Trace (prepare r big) (r.before big) .typeError h ↔
    Ranges.Runs (r.ops big) (r.before big) (r.request big) (.typeError,h) :=
  ResizeRanges.prepare_iff

theorem convert_iff {h : Memory} :
    Trace (convert r big) (r.before big) .typeError h ↔
    Ranges.Converts (r.ops big) 4 (r.before big) (r.request big) (.typeError,h) := by
  rw [Trace,Flow.Linear.trace_iff,convert,Flow.TypedRanges.convert_effect
    (ResizeRanges.models (capacity r) r.change big),Ranges.converts_iff]
  rfl

structure Rejected (r : Scenario) (big : Bool) : Prop where
  before : Converted r big
  early : r.early big = true → capacity r (r.before big) = none ∧
    Trace (prepare r big) (r.before big) .typeError (r.before big)
  late : r.early big = false → capacity r (r.before big) = some 4 ∧
    ∃ h, Trace (convert r big) (r.before big) .typeError h ∧ h.extra.resized = true
  outcome : ∃ h, Trace (prepare r big) (r.before big) .typeError h ∧ h.extra.resized = true

theorem rejected_iff : Rejected r big ↔ r.Rejected big := by
  constructor
  · intro h
    refine ⟨converted_iff.mp h.before,fun early =>
      ⟨(h.early early).1,prepare_iff.mp (h.early early).2⟩,?_,?_⟩
    · intro late
      obtain ⟨size,t,ran,changed⟩ := h.late late
      exact ⟨size,t,convert_iff.mp ran,changed⟩
    · obtain ⟨t,ran,changed⟩ := h.outcome
      exact ⟨t,prepare_iff.mp ran,changed⟩
  · intro h
    refine ⟨converted_iff.mpr h.beforeCall,fun early =>
      ⟨(h.earlyInvalid early).1,prepare_iff.mpr (h.earlyInvalid early).2⟩,?_,?_⟩
    · intro late
      obtain ⟨size,t,ran,changed⟩ := h.lateInvalid late
      exact ⟨size,t,convert_iff.mpr ran,changed⟩
    · obtain ⟨t,ran,changed⟩ := h.outcome
      exact ⟨t,prepare_iff.mpr ran,changed⟩

end JsProof.Test262.ResizeFill
