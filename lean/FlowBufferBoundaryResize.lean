import FlowBufferBoundaryReference
import FlowBufferSlotsGroup

/-!
Take the observed length getter on the successful arm only.
Both arms retain a live source and execute the fixed-length slice.
The record returned by resize records the slice slots, while the
stronger machine statement also retains both stores.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.BufferBoundaryComposition
open Values Objects Objects.Buffers Objects.Buffers.Attempt Flow.Linear Flow.Linear.Sample
open BufferBoundary LinearSweep
open BufferAttemptComposition (attemptPlan attempt_eq)
variable {p : BufferBoundary.Program} {strict resources : Bool} {b : Init}
  {n : Option Nat} {e : Nat} {r : BufferBoundary.Result} {pair : BufferBoundary.Pair}


open DataViewFlow (Trace)

def resizeBlock (size : Nat) (resources : Bool) : Code Resizable.Block Bool :=
  .read fun current =>
    if resources && decide (size ≤ current.maximum) then
      .write (Resizable.resized 0 current size) (.done true)
    else .done false

theorem block_iff {size : Nat} {ok : Bool} {source t : Resizable.Block} :
    Trace (resizeBlock size resources) source ok t ↔ Resizable.Resize 0 source size resources (ok,t) := by
  rw [Trace,trace_iff,resizeBlock,effect,← Resizable.resize_iff,Resizable.resize]
  split
  · rw [effect,effect,Option.some.injEq]
  · rw [effect,Option.some.injEq]

def getSize (x : Resizable.Block) (e : Nat) : Code Unit Unit :=
  (isolate (.project x) (BufferSlotsComposition.report (.byteLength false)
    (some (.number (.ofNat e))))).bind fun _ => .done ()

theorem size_iff {x : Resizable.Block} :
    Seen (getSize x e) () ↔
    BufferSlots.Observes (.byteLength false) (.project x) (some (.number (.ofNat e))) := by
  rw [getSize,composed]
  constructor
  · rintro ⟨⟨n,t⟩,read,_⟩
    exact (BufferSlotsComposition.report_iff.mp (isolate_trace.mp read).1).1
  · intro ok
    exact ⟨(_,Slots.project x),isolate_trace.mpr
      ⟨BufferSlotsComposition.report_iff.mpr ⟨ok,rfl,rfl⟩,rfl⟩,done.mpr rfl⟩

def slice (x : Resizable.Block) : Code DataViews.Bytes Unit :=
  .read fun h => .write (Move.copied 0 1 x.size x.size h) (.done ())

theorem copied (x : Resizable.Block) :
    Trace (slice x) x.data () (Move.copied 0 1 x.size x.size x.data) ∧
    Move.Copy 0 1 x.size x.size x.data (Move.copied 0 1 x.size x.size x.data) :=
  ⟨trace_iff.mpr rfl,Move.copy_bytes (by decide) _ _ _⟩

def measured (e : Nat) (ok : Bool) (x : Resizable.Block) : Code Unit BufferBoundary.Result :=
  (if ok then getSize x e else .done ()).bind fun _ =>
  (isolate x.data (slice x)).bind fun _ => .done (result ok x)

theorem measured_iff {x : Resizable.Block} {ok : Bool} :
    Seen (measured e ok x) r ↔
      (ok = true → BufferSlots.Observes (.byteLength false) (.project x)
        (some (.number (.ofNat e)))) ∧ r = result ok x := by
  rw [measured,followed,composed]
  have read : Seen (if ok then getSize x e else .done ()) () ↔
      (ok = true → BufferSlots.Observes (.byteLength false) (.project x)
        (some (.number (.ofNat e)))) := by
    cases ok
    · exact ⟨(fun _ h => nomatch h),fun _ => done.mpr rfl⟩
    · exact ⟨fun h _ => size_iff.mp h,fun h => size_iff.mpr (h rfl)⟩
  rw [read]
  exact and_congr_right fun _ => ⟨fun ⟨_,_,endOf⟩ => done.mp endOf,
    fun eq => ⟨((),_),isolate_trace.mpr ⟨(copied x).1,rfl⟩,done.mpr eq⟩⟩

def trial (b : Init) (n : Option Nat) (e : Nat) (resources : Bool) :=
  (isolate b.block (resizeBlock (len n) resources)).bind fun out =>
    measured e out.1 out.2

theorem trial_iff : Seen (trial b n e resources) r ↔ Step b n e resources r := by
  rw [trial,composed]
  constructor
  · rintro ⟨⟨ok,t⟩,first,next⟩
    have resized := block_iff.mp (isolate_trace.mp first).1
    obtain ⟨read,rfl⟩ := measured_iff.mp next
    cases ok with
    | false => exact .caught resized
    | true => exact .normal resized (read rfl)
  · intro ok
    cases ok with
    | caught step =>
      exact ⟨(false,_),isolate_trace.mpr ⟨block_iff.mpr step,rfl⟩,
        measured_iff.mpr ⟨(fun h => nomatch h),rfl⟩⟩
    | normal step read =>
      exact ⟨(true,_),isolate_trace.mpr ⟨block_iff.mpr step,rfl⟩,
        measured_iff.mpr ⟨(fun _ => read),rfl⟩⟩

end JsProof.Test262.BufferBoundaryComposition
