import FlowTypedCtorCopyLane
import Test262TypedRABOriginCast

/-! Use the constructor VM for nonzero destination offsets. The
rebased record is internal address arithmetic only. No new view is
constructed in the object store and no bound check uses this record. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeConversion
open Objects.TypedArrays (Element Witness)
open Objects.TypedArrays.Transfer (lane)
open Objects.DataViews (Bytes)
open TypedRABOrigin (Converted)
open TypedArrayResize (format)
open TypedCtorCopy (readAt)
open TypedCtorCopyComposition (same_read)
open TypedFill (Same)
open Flow.Linear (Code machine fetch fetch_runs)
open Flow (Runs)
open DataViewFlow (Trace)
variable {src dst : Witness} {le : Bool} {i n m shift : Nat} {h k s t : Bytes}

def atOffset (dst : Witness) (shift : Nat) : Witness :=
  {dst with view := {dst.view with offset := dst.view.offset + shift * dst.view.element.bytes}}

theorem shifted :
    lane (atOffset dst shift).view le i = lane dst.view le (shift+i) := by
  unfold lane atOffset
  dsimp only
  rw [Nat.add_mul,Nat.add_assoc]

theorem offset_iff :
    Converted src dst le shift i n h k ↔
      TypedCtorCopy.Converted src (atOffset dst shift) le i n h k := by
  constructor
  · intro ok
    induction ok with
    | done => exact .done
    | next read enc write _ ih =>
      exact .step read enc (by rw [shifted];exact write) ih
  · intro ok
    induction ok with
    | done => exact .done
    | step read enc write _ ih =>
      rw [shifted] at write
      exact .next read enc write ih

def convert (src dst : Witness) (le : Bool) (shift : Nat) :=
  TypedCtorCopyComposition.convert src (atOffset dst shift) le

theorem converted (ran : Runs machine (convert src dst le shift i n) h () k) :
    Converted src dst le shift i n h k :=
  offset_iff.mpr (TypedCtorCopyComposition.converted ran)

theorem realize (ok : Converted src dst le shift i n h k) (same : Same s h) :
    ∃ last, Runs machine (convert src dst le shift i n) s () last ∧ Same last k :=
  TypedCtorCopyComposition.realize (offset_iff.mp ok) same

theorem append :
    Trace (convert src dst le shift i (n+m)) h () t ↔
    ∃ mid, Trace (convert src dst le shift i n) h () mid ∧
      Trace (convert src dst le shift (i+n) m) mid () t :=
  TypedCtorCopyComposition.convert_append

end JsProof.Test262.ResizeConversion
