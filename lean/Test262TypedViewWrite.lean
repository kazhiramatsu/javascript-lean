import Test262TypedViewPlan
import Test262IteratorResizeEditBytes
import Test262TypedArrayWriteDefine
import Test262TypedSearchKey
import Test262TypedJoinGrowthMemory

/-! Relate a receiver-relative canonical index to the shared backing
store. A successful write has exactly one absolute byte span. All views
can subsequently read the same updated buffer image. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.TypedViewWrite
open Values Objects TypedViewPlan
open TypedArrays (Element)
open DataViews (Span Format)
open IteratorResize (Region Image Buffer span extent)
open ForOf.Resize (scalar conversion load)
open TypedArrayResize (format)
open TypedArrayIndex (Valid Snapshot)
open TypedArrayWrite (State)
open Resizable (Block)

def layout (x : Slot) (r : Region) (e : Element) (le : Bool) :
    TypedArrayWrite.Layout := ⟨x.index,r.view e,le⟩

def store {S} (b : Block) (h : Heap S) : State S := ⟨.live b.size,b.data,h⟩

def sample (x : Slot) (r : Region) (e : Element) (le : Bool) (b : Block) : Snapshot :=
  ⟨witness x r e b,le,b.data⟩

def count (r : Region) (s : Buffer) := (r.length s.size).getD 0

theorem address (x : Slot) (r : Region) (e : Element) (le : Bool)
    (b : Block) (n i : Nat) :
    (sample x r e le b).span i = (span e n).span le (r.offset+i) := by
  change Span.mk 0 (r.offset*e.bytes+i*e.bytes) e.bytes le =
    Span.mk 0 ((r.offset+i)*e.bytes) e.bytes le
  rw [Nat.add_mul]

theorem converted (e : Element) (v : Nat) :
    TypedArrayIndex.converted e (scalar e v) = conversion e v := by
  cases e <;> rfl

variable {r : Region} {s : Buffer} {e : Element} {le : Bool}
  {b : Block} {i v : Nat}

theorem within (present : i < count r s) : r.offset+i < s.size := by
  unfold count at present
  cases found : r.length s.size with
  | none => rw [found] at present; exact False.elim (Nat.not_lt_zero _ present)
  | some n =>
    rw [found] at present
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left present _) (IteratorResize.room found)

theorem available (image : Image e le s b) (small : i < 10)
    (present : i < count r s) (x : Slot) : Valid (witness x r e b) (.ofNat i) i := by
  have size : (witness x r e b).length = r.length s.size := IteratorResize.measured image
  unfold count at present
  cases found : r.length s.size with
  | none => rw [found] at present; exact False.elim (Nat.not_lt_zero _ present)
  | some n =>
    rw [found] at present
    exact (TypedSearch.key_proof small).valid _ _ (size.trans found) present

theorem unavailable (image : Image e le s b) (small : i < 10)
    (absent : ¬ i < count r s) (x : Slot) :
    ∀ j, ¬Valid (witness x r e b) (.ofNat i) j := by
  have size : (sample x r e le b).record.length = r.length s.size :=
    IteratorResize.measured image
  apply TypedArrayIndex.absent_iff.mp (TypedJoinGrowth.absent (a:=sample x r e le b) small ?_)
  rw [size]
  exact absent

theorem changed (image : Image e le s b) (live : i < s.size) (small : v < 21) :
    ∃ word nan, (format e).encode (conversion e v) = some (word,nan) ∧
      (i+1)*e.bytes ≤ b.size ∧
      Image e le (IteratorStable.setCell s i v)
        (extent e s.size (((span e s.size).span le i).write word b.data)) := by
  obtain ⟨word,nan,encoded,decoded⟩ := IteratorResizeEdit.exact e small
  let src := span e s.size
  let dst := src.span le i
  have effect := dst.stores word b.data
  have fits : (i+1)*e.bytes ≤ b.size := by
    rw [image.size]
    exact Nat.mul_le_mul_right _ live
  refine ⟨word,nan,encoded,fits,image.bound,rfl,rfl,?_⟩
  intro k valid
  change (format e).decode ((src.span le k).read (dst.write word b.data)) =
    .primitive (scalar e (if k = i then v else s.cell k))
  by_cases same : k = i
  · subst k
    have fits : word < 256^dst.width := by
      change word < 256^e.bytes
      rw [← (TypedArrayResize.codec _).1]
      exact (Format.encoded encoded).1
    rw [ite_eq_left rfl,effect.recovered,Nat.mod_eq_of_lt fits]
    exact decoded
  · rw [ite_eq_right same,effect.framed (ForOf.Typed.apart src le (Ne.symm same))]
    exact image.atIndex _ valid

end JsProof.Test262.TypedViewWrite
