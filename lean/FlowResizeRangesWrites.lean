import FlowDataViewEvents
import FlowTypedCallbackWriteElement
import FlowLinearGuard
import Test262TypedRABFillWrites

/-! Commit an interval through the same integer-indexed element writes
as ordinary assignment. Check the lane after conversion at each step. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeRanges

open Flow.Linear (Code machine store require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open TypedArrayWrite (Layout position position_iff)
open TypedRABFill (Writes)
variable {S : Type} {c : Layout} {s t : TypedArrayWrite.State S}
  {i n m : Nat} {x : Values.Datum}

def write (c : Layout) (x : Values.Datum) (i : Nat) :
    Nat → Code (TypedArrayWrite.State S) Unit
  | 0 => .done ()
  | n+1 => .read fun s =>
      require (position (c.record s) (.ofNat i) = some i) <|
        (TypedWriteComposition.commit c (.ofNat i) x).bind fun _ =>
          write c x (i+1) n

theorem writes_iff : Trace (write c x i n) s () t ↔ Writes c x s i n t := by
  constructor
  · induction n generalizing s i with
    | zero =>
      rw [Trace,Flow.VM.execution_iff,write,Runs.done_iff]
      rintro ⟨_,rfl⟩
      exact .done
    | succ n ih =>
      rw [Trace,Flow.VM.execution_iff,write,Runs.read_iff,require_iff,Runs.bind_iff]
      rintro ⟨valid,⟨⟩,u,first,next⟩
      exact .next (position_iff.mp valid) (TypedWriteComposition.commit_iff.mp
        (Flow.VM.execution_iff.mpr first)) (ih (Flow.VM.execution_iff.mpr next))
  · intro h
    induction h with
    | done => exact Flow.VM.execution_iff.mpr .done
    | next valid first _ ih =>
      exact Flow.VM.execution_iff.mpr (.read (require_iff.mpr ⟨position_iff.mpr valid,
        Runs.bind_iff.mpr ⟨(),_,Flow.VM.execution_iff.mp
          (TypedWriteComposition.commit_iff.mpr first),Flow.VM.execution_iff.mp ih⟩⟩))

theorem frame (h : Trace (write c x i n) s () t) :
    t.capacity = s.capacity ∧ t.heap = s.heap ∧
      ∀ b k, b ≠ c.view.buffer → t.bytes b k = s.bytes b k :=
  (writes_iff.mp h).frame

theorem outside {j : Nat} (h : Trace (write c x i n) s () t)
    (away : j < i ∨ i+n ≤ j) : (c.snapshot t).value j = (c.snapshot s).value j :=
  (writes_iff.mp h).outside away

end JsProof.Test262.ResizeRanges
