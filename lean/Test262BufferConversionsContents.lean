import Test262BufferConversionsTable
import Test262BufferCopyPaint

/-!
The whitespace loop selects exactly the string and numeric rows. Two independent fresh buffers support the dense comparison.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferConversions
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Lock

def printable : Datum → Bool
  | .number _ | .text _ => true
  | _ => false

theorem padded_literal (e : Entry) (ok : e.row.raw.read = some d) :
    padded e = printable d := by
  rw [padded]
  cases tag : e.row.raw <;> rw [tag] at ok
  case decimal neg n tail =>
    cases tail with
    | none =>
      rw [Atom.read] at ok
      cases num : Decimal.ofParts neg n 0 <;> rw [num] at ok <;> cases ok
      rfl
    | some k =>
      rw [Atom.read] at ok
      split at ok
      · cases num : Decimal.ofParts neg (10*n+k) (-1) <;> rw [num] at ok <;> cases ok
        rfl
      · cases ok
  case text =>
    rw [Atom.read] at ok
    split at ok <;> cases ok
    rfl
  all_goals rw [Atom.read] at ok; cases ok; rfl

theorem pad_iff (ok : ResolvedBy f e.row a) : padded e = true ↔ ∃ t, a.padded = some t := by
  rw [padded_literal e ok.literal]
  have pad := ok.pad
  cases raw : a.raw <;> simp only [raw,padding] at pad
  case number n =>
    cases h : spellNumber n <;> rw [h] at pad
    · cases pad
    · have eq := Option.some.inj pad
      exact ⟨fun _ => ⟨_,eq.symm⟩,fun _ => rfl⟩
  case text => exact ⟨fun _ => ⟨_,(Option.some.inj pad).symm⟩,fun _ => rfl⟩
  all_goals
    rw [← Option.some.inj pad]
    constructor
    · intro no; cases no
    · rintro ⟨_,no⟩; cases no

theorem whitespace_literal :
    Text.quoted '"' (bytes "\\t\\v\\f\\uFEFF\\u3000\\n\\r\\u2028\\u2029\"") =
      some (spaces,[]) := by kernel_rfl

def Filled (h : DataViews.Bytes) : Prop :=
  Move.paint 0 0 (BufferCopy.patternAt 0 8) DataViews.zeros = some h

theorem make32 :
    Slots.create false 32 none = some (.array 32 none) ∧
    ∃ h, Filled h ∧ ∀ le, Move.Painted 0 le 0 (BufferCopy.patternAt 0 8) DataViews.zeros h := by
  obtain ⟨h,done⟩ := BufferCopy.paint_complete 0 0 DataViews.zeros (by decide : 0 + 8 ≤ 255)
  exact ⟨by kernel_rfl,h,done,Move.paint_sound done⟩

theorem filled_byte (written : Filled h) (le : Bool) {i} (within : i < 8) :
    Move.peek 0 h le i = sizeValue (i+1) :=
  BufferCopy.painted_byte (Move.paint_sound written le) (by decide) within

/-- Each call uses a fresh buffer. The dense reference array is taken
from a separately allocated buffer with the same eight writes. -/
theorem fresh_same (left : ResolvedBy .slice r a) (right : ResolvedBy .slice u z)
    (written : Filled h) (other : Filled k) (le : Bool) {i} (valid : i < expected r u) :
    Move.peek 2 (Slice.copy 0 2 (portion r u).first (portion r u).count h) le i =
      Move.peek 0 k le ((reference a z).start+i) := by
  have eq : h = k := Option.some.inj (written.symm.trans other)
  rw [← eq]
  exact (same_contents left right h le valid).2

end JsProof.Test262.BufferConversions
