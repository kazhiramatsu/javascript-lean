import FlowResizeBoundAttempt
import FlowLinearAsk
import FlowLinearObservations

/-! Record the exact fault and final state for each construction.
Do not conflate alignment, offset and count failures. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeBound
open Objects.TypedArrays (Element)
open Flow.Linear (Code machine effect require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open TypedRABBound (Form Exact Attempt backing live projected)
open TypedArrayStates (bufferId targetId)
open TypedCtorBufferComposition (invoke invoke_iff enter enter_iff)
variable {e : Element} {w n i : Nat} {f : Form} {q : Attempt} {p : TypedRABBound.Program}
open Flow.Linear (ask ask_iff isolate isolate_iff)
open Flow.Linear.Observations (Collected)
open TypedRegionComposition (Answer)

def count (w : Nat) : Option Form → Code Unit Unit
  | none => .done ()
  | some x => check w x

theorem count_iff :
    Trace (count e.bytes q.count) () () () ↔
      ∀ x, q.count = some x → Trace (check e.bytes x) () () () := by
  cases q.count with
  | none => exact ⟨fun _ _ no => (nomatch no),fun _ => Flow.VM.execution_iff.mpr .done⟩
  | some f => exact ⟨fun h _ eq => Option.some.inj eq ▸ h,fun h => h f rfl⟩

def attempt (e : Element) (n : Nat) (q : Attempt) : Code TypedCtorBuffer.State Answer :=
  ask (check e.bytes q.offset) fun _ => ask (count e.bytes q.count) fun _ =>
    invoke e (backing n) (q.call e.bytes)

theorem fault (q : Attempt) (w : Nat) :
    (q.cause w).error = .rangeError := by
  rw [Attempt.cause]
  split
  · rfl
  · cases q.count <;> rfl

theorem attempt_iff :
    Runs machine (attempt e n q) (live n) (.error (q.cause e.bytes)) (live n) ↔
    Applies q e n := by
  rw [attempt,ask_iff]
  constructor
  · rintro ⟨⟨⟩,offset,rest⟩
    obtain ⟨⟨⟩,length,run⟩ := ask_iff.mp rest
    exact ⟨fun _ => enter_iff.mpr ⟨.object,rfl⟩,offset,count_iff.mp length,
      Flow.VM.execution_iff.mpr run,fault q _⟩
  · intro h
    exact ⟨(),h.first,ask_iff.mpr ⟨(),count_iff.mpr h.count,Flow.VM.execution_iff.mp h.outcome⟩⟩

def Batch (e : Element) (n : Nat) (xs : List Attempt) :=
  Collected (fun q => isolate (live n) (attempt e n q))
    (fun q => (.error (q.cause e.bytes),live n)) xs

theorem batch_iff {xs : List Attempt} :
    Batch e n xs ↔ ∀ q ∈ xs, q.Applies e n := by
  rw [Batch, Flow.Linear.Observations.all]
  refine forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [isolate_iff,and_iff_left rfl,attempt_iff,applies_iff]

end JsProof.Test262.ResizeBound
