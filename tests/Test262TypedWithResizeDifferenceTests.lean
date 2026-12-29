import Test262TypedWithResizeDifference
import Test262Reflexivity

/-!
Conditional projections for a late rebase. These do not change the
standard receiver rules. They compare the numeric byte output or the
first failed store with the two-engine observation table.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWithResize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes History Encoding Update Admits replay)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same raises finish)
open TypedArrays.Replacement (Plan Checked plan)
open TypedColumn (normalize Writes Normalized)
open TypedTracking (Shape Origin Transition Seen snap witness layout)
open TypedSetGate (isBig)
open TypedWith (Image Copied input)
open TypedSpan (Every every)
open TypedCallback.Read (nat increment)

open TypedArrays.Relative (within)
open TypedSpeciesDefault (fresh)

set_option maxHeartbeats 1000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedWithResize.Selected.reject
#print axioms JsProof.Test262.TypedWithResize.Passed.range_cause
#print axioms JsProof.Test262.TypedWithResize.Pass.range_cause
#print axioms JsProof.Test262.TypedWithResize.Cause.numeric
#print axioms JsProof.Test262.TypedWithResize.grow_offset
#print axioms JsProof.Test262.TypedWithResize.shrink_offset

theorem minus_one : ArraySearch.truncate (Number.ofInt (-1)) = .negative 0 := by kernel_rfl

/-- Recompute -1 relative to the later length. The copy loop is still
bounded by the saved count. This is a hypothesis about a comparison
model, not an alternative rule selected by the verifier. -/
def late (s : TypedTracking.Shape) := within s.next (.negative 0) s.next

abbrev fill : Datum := .number (.ofNat 123)
abbrev grow : TypedTracking.Shape := ⟨0,4,4,none⟩
abbrev shrink : TypedTracking.Shape := ⟨4,4,1,none⟩
abbrev bigShrink : TypedTracking.Shape := ⟨2,2,1,none⟩

theorem late_growth {h : Bytes} {le : Bool}
    (transfer : Transition grow .float64 le h) :
    within grow.count (.negative 0) grow.next = none ∧ late grow = some 3 ∧
    Copied (snap .float64 grow.next le (grow.post .float64 h).data) grow.count 3 fill [] :=
  ⟨(grow_offset (m:=4) (by decide)).1,(grow_offset (m:=4) (by decide)).2,
    TypedWith.copied transfer.after (by decide) (independent _ _ _) rfl⟩

theorem late_shrink {h : Bytes} {le : Bool}
    (transfer : Transition shrink .float64 le h) :
    within shrink.count (.negative 0) shrink.next = none ∧ late shrink = some 0 ∧
    Copied (snap .float64 shrink.next le (shrink.post .float64 h).data) shrink.count 0 fill
      [fill,.number .nan,.number .nan,.number .nan] := by
  obtain ⟨miss,hit⟩ := shrink_offset (n:=4) (by decide)
  have result : normalize .float64 (input (shrink.final .float64) 0 fill 0 4) =
      some [fill,.number .nan,.number .nan,.number .nan] := by kernel_rfl
  exact ⟨miss,hit,TypedWith.copied transfer.after (by decide) (independent _ _ _) result⟩

theorem late_big {h : Bytes} {le : Bool}
    (transfer : Transition bigShrink .bigInt64 le h) :
    let a := snap .bigInt64 bigShrink.next le (bigShrink.post .bigInt64 h).data
    let dst := fresh .bigInt64 bigShrink.count
    within bigShrink.count (.negative 0) bigShrink.next = none ∧ late bigShrink = some 0 ∧
    TypedWith.Take a 0 (.big 0) 0 (.big 0) ∧
    (∃ log, Writes dst le 0 [.big 0] [.big 0] [] log ∧ Admits Update.word log) ∧
    TypedWith.Take a 0 (.big 0) 1 .undef ∧
    TypedArrayWrite.scalar (TypedArrayWrite.isBig dst.view.element) .undef = some .typeError := by
  have lane : TypedColumn.lane .bigInt64 (.big 0) = some (.big 0) := by kernel_rfl
  have encoded : Normalized (fresh .bigInt64 2).view.element [.big 0] [.big 0] :=
    .cons (TypedColumn.lane_iff.mp lane) .nil
  obtain ⟨log,write⟩ := encoded.written (w:=fresh .bigInt64 2) le 0 []
  obtain ⟨miss,hit⟩ := shrink_offset (n:=2) (by decide)
  exact ⟨miss,hit,.replacement rfl,⟨log,write,write.admits⟩,
    .original (by decide) (transfer.after.read (i:=1) (by decide)),rfl⟩

#print axioms JsProof.Test262.TypedWithResize.minus_one
#print axioms JsProof.Test262.TypedWithResize.late_growth
#print axioms JsProof.Test262.TypedWithResize.late_shrink
#print axioms JsProof.Test262.TypedWithResize.late_big
end JsProof.Test262.TypedWithResize
