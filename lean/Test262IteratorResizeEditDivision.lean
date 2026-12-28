import Test262IteratorResizeEditSyntax
import Test262CompoundNumbers

/-!
ReadDataFromBuffer derives an element count by dividing byteLength by
the element width. Check the Number division for every allowed size
and all four widths before interpreting its fresh fixed view.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResizeEdit
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (emitted cells concrete atIndex)
open IteratorStable (Rule Write Mutation Setup)
open KeyedTable.Read (take text word datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)
open IteratorResizeCallback (normalize)
open IteratorResizeCallback.Read (same compare items)
open IteratorRegrow (Views)
open IteratorResize (span)
open IteratorStable (setCell)
open ForOf.Resize (scalar conversion load)
open TypedArrays (SetRead)


open Compound.ArithmeticNumber (quotient)

def divisions (width : Nat) : Nat → Bool
  | 0 => true
  | n+1 => decide (quotient (.ofNat (n*width)) (.ofNat width) = some (.ofNat n)) &&
      divisions width n

set_option maxHeartbeats 2000000 in
set_option exponentiation.threshold 4096 in
theorem widths (e : Element) : divisions e.bytes 9 = true := by
  have single : divisions 1 9 = true := by kernel_rfl
  have small : divisions 2 9 = true := by kernel_rfl
  have medium : divisions 4 9 = true := by kernel_rfl
  have wide : divisions 8 9 = true := by kernel_rfl
  have width : e.bytes = 1 ∨ e.bytes = 2 ∨ e.bytes = 4 ∨ e.bytes = 8 := by cases e <;> decide
  rcases width with one|two|four|eight
  · rw [one]; exact single
  · rw [two]; exact small
  · rw [four]; exact medium
  · rw [eight]; exact wide

theorem division {n i width} (good : divisions width i = true) (lt : n < i) :
    quotient (.ofNat (n*width)) (.ofNat width) = some (.ofNat n) := by
  induction i with
  | zero => cases lt
  | succ i ih =>
    obtain ⟨hit,rest⟩ := Bool.and_eq_true_iff.mp good
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with eq|less
    · subst n;exact of_decide_eq_true hit
    · exact ih rest less

theorem count {e : Element} {le s b} (image : Image e le s b) :
    quotient (.ofNat b.size) (.ofNat e.bytes) = some (.ofNat s.size) := by
  rw [image.size]
  exact division (widths e) (Nat.lt_succ_of_le image.bound)
end JsProof.Test262.IteratorResizeEdit
