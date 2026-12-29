import Test262TypedRABRestoredCells

/-!
The same numeric [[Set]] used for the ignored-write theorem commits
a real endian-dependent byte write while the view is in bounds. Other
indices are preserved because the spans do not overlap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABRestored
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Visits)
open TypedArrayIndex (Snapshot)
open DataViews (Bytes zeros)
open Resizable (Block Resize resized)
open TypedArrayResize (format)
open IteratorResize (span)
open ForOf.Resize (load scalar conversion)
open Assign (indexKey)

variable {e : Element} {le : Bool} {n k i v : Nat} {b : Block}

def put (e : Element) (le : Bool) (n i word : Nat) (b : Block) :=
  {b with data := ((span e n).span le i).write word b.data}

theorem encoded (e : Element) (le : Bool) (n v : Nat) :
    TypedArrayWrite.encode (layout e le n) (scalar e v) = (format e).encode (conversion e v) := by
  cases e <;> rfl

theorem write_same {word : Nat} {nan : Bool}
    (ok : n*e.bytes ≤ b.size) (small : i < 10) (valid : i < n)
    (enc : (format e).encode (conversion e v) = some (word,nan)) :
    Set e le n i v b (put e le n i word b) := by
  refine ⟨rfl,rfl,?_⟩
  intro S hook call h
  have kp := TypedSearch.key_proof small
  have hit := kp.valid (snap e le n b).record n (visible ok) valid
  have state_eq : state (put e le n i word b) h =
      TypedArrayWrite.write (layout e le n) (state b h) i word := by
    unfold TypedArrayWrite.write
    change _ = TypedArrayWrite.State.mk _ (((snap e le n b).span i).write word b.data) h
    rw [snapshot_span]
    rfl
  rw [state_eq]
  exact TypedArrayWrite.indexed_iff.mpr ⟨_,kp.canonical,
    .same rfl (.done (.scalar rfl (cast_ok e v)) (.hit hit ((encoded e le n v).trans enc)))⟩

theorem written (ok : n*e.bytes ≤ b.size) (small : i < 10)
    (valid : i < n) (value : v < 11) (le : Bool) :
    ∃ t, Set e le n i v b t ∧ load e le i t = .primitive (scalar e v) ∧
      ∀ j, j ≠ i → load e le j t = load e le j b := by
  obtain ⟨word,nan,enc,dec⟩ := IteratorResize.small e value
  have store := ((span e n).span le i).stores word b.data
  refine ⟨put e le n i word b,write_same ok small valid enc,?_,?_⟩
  · have fit : word < 256^((span e n).span le i).width := by
      change word < 256^e.bytes
      rw [← (TypedArrayResize.codec e).1]
      exact (DataViews.Format.encoded enc).1
    exact (congrArg (format e).decode (store.recovered.trans (Nat.mod_eq_of_lt fit))).trans dec
  · intro j diff
    exact congrArg (format e).decode (store.framed (ForOf.Typed.apart (span e n) le (Ne.symm diff)))

inductive Writes (e : Element) (le : Bool) (n : Nat) (b : Block) : Nat → Block → Prop
  | nil : Writes e le n b 0 b
  | step {k : Nat} : Writes e le n b k t → Set e le n k k t u → Writes e le n b (k+1) u

theorem filled (ok : n*e.bytes ≤ b.size) (small : n ≤ 10) (bound : k ≤ n) (le : Bool) :
    ∃ t, Writes e le n b k t ∧ t.size = b.size ∧ t.maximum = b.maximum ∧
      ∀ i, i < k → load e le i t = .primitive (scalar e i) := by
  induction k with
  | zero => exact ⟨b,.nil,rfl,rfl,fun i lt => False.elim (Nat.not_lt_zero i lt)⟩
  | succ k ih =>
    obtain ⟨t,wrote,size,maximum,old⟩ := ih (Nat.le_of_succ_le bound)
    have digit : k < 10 := Nat.lt_of_lt_of_le bound small
    obtain ⟨u,one,now,rest⟩ := written (e:=e) (n:=n) (b:=t)
      (by rw [size];exact ok) digit bound (Nat.lt_succ_of_lt digit) le
    refine ⟨u,.step wrote one,one.1.trans size,one.2.1.trans maximum,?_⟩
    intro i lt
    by_cases last : i = k
    · subst i;exact now
    exact (rest i last).trans (old i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ lt) last))
end JsProof.Test262.TypedRABRestored
