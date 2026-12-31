import Test262SmTypedSpeciesCreate
import Test262TypedSliceCastConvert
import Test262SmTypedOffsetDense

/-!
Slice transfer by indexed reads and writes. The source and target indices need not coincide. Every write preserves every other buffer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedSpecies
open Objects
open Values (Datum Number Text)
open GeneratorMeta (V key num flag ascii unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Species (Arguments Produced big)
open ByteConversions (Column atIndex)
open TypedSpecies (Memory Changed call selection symbol customId sourceBuffer outputBuffer resultId)
open TypedSpeciesDefault (fresh fresh_length)
open SpeciesConstructor (Selected ctorKey)

open DataViews (Bytes zeros)
open TypedArrayIndex (Snapshot region Filled)
open SmTypedDense (blank Numeric)
open SmTypedSeries (cell)
open TypedArrays.Window (Span Copied clone)
open TypedSliceCast (Gets)
open TypedSetSameResize (OwnWrite exact)

-- Different element types visit the input starting at offset i and the result
-- starting at offset j. The intermediate heap threads through each Get/Set pair.
inductive Cycle (a r : Witness) (le : Bool) : Nat → Nat → Column → Bytes → Bytes → Prop where
  | nil : Cycle a r le i j [] h h
  | next : Gets a le i x h → OwnWrite r le j x h t →
      Cycle a r le (i+1) (j+1) xs t k → Cycle a r le i j (x::xs) h k

variable {a r : Witness} {m n i j : Nat} {xs : Column} {le : Bool} {h : Bytes}

theorem cast (apart : a.view.buffer ≠ r.view.buffer)
    (input : a.length = some n) (output : r.length = some m) (small : n ≤ 10) (short : m ≤ 10)
    (room : i+xs.length ≤ n) (space : j+xs.length ≤ m)
    (before : TypedSliceCast.Reads a le i xs h) (valid : xs.all (exact r.view.element) = true) :
    ∃ k, Cycle a r le i j xs h k ∧ Filled r le j xs h k ∧
      ∀ block, block ≠ r.view.buffer → ∀ u, k block u = h block u := by
  induction xs generalizing i j h with
  | nil => exact ⟨h,.nil,.nil,fun _ _ _ => rfl⟩
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true,exact,Bool.and_eq_true,decide_eq_true_eq] at valid
    obtain ⟨⟨scalar,ok⟩,rest⟩ := valid
    obtain ⟨word,nan,encode,decode⟩ := ByteConversions.compare_iff.mp ok
    have inside : i < n := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) room
    have allowed : j < m := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) space
    let key := TypedSearch.key_proof (Nat.lt_of_lt_of_le inside small)
    let name := TypedSearch.key_proof (Nat.lt_of_lt_of_le allowed short)
    have get : Gets a le i x h := by
      intro S call mem fuel
      have hit := (TypedArrayIndex.present (a:=⟨a,le,h⟩) key.canonical
        (key.valid _ _ input inside) mem fuel).2.2 call (.object a.id)
      have got := before 0 x rfl
      rw [Nat.add_zero] at got
      rw [got] at hit
      exact hit
    let t := (region r le j).write word h
    have set : OwnWrite r le j x h t := by
      intro S hook call mem
      apply TypedArrayWrite.indexed_iff.mpr
      exact ⟨_,name.canonical,.same rfl
        (.done (.scalar rfl scalar) (.hit (name.valid _ _ output allowed) encode))⟩
    have store := (region r le j).stores word h
    have tail : TypedSliceCast.Reads a le (i+1) xs t :=
      TypedSliceCast.read_tail before (fun u => store.outside _ u (.inl apart))
    have next : i+1+xs.length ≤ n := by rw [Nat.add_assoc,Nat.add_comm 1]; exact room
    have next' : j+1+xs.length ≤ m := by rw [Nat.add_assoc,Nat.add_comm 1]; exact space
    obtain ⟨k,cycle,fill,kept⟩ := ih next next' tail rest
    exact ⟨k,.next get set cycle,.cons encode decode store fill,
      fun block outside u => (kept block outside u).trans (store.outside _ u (.inl outside))⟩

theorem zeros_fit {e : Element} (ok : Numeric e) (n : Nat) :
    (blank n).all (exact e) = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [blank,List.replicate_succ,List.all_cons,Bool.and_eq_true,exact,Bool.and_eq_true,
      decide_eq_true_eq]
    refine ⟨⟨?_,ByteConversions.compare_iff.mpr ⟨0,false,ok.encode,ok.decode⟩⟩,ih⟩
    have no := ok.number
    cases e <;> first | rfl | cases no

theorem read_zero (ok : Numeric a.view.element) (le : Bool) (i n : Nat) :
    TypedSliceCast.Reads a le i (blank n) zeros :=
  fun _ _ hit => (SmTypedDense.replicated a ok le i n).read hit

end JsProof.Test262.SmTypedSpecies
