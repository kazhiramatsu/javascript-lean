import Test262TypedRABOriginCast

/-!
Induction over the length of a typed source. A read after each
partial write still observes the same source since the two backing
buffers are distinct. Every destination element outside the selected
interval survives, including any earlier writes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABOrigin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayResize (format)
open TypedArrays.Species (big)
open ForOf.Resize (scalar conversion)
open TypedCtorCopy (readAt)
open TypedArrays.Transfer (lane Copied)
open DataViews (Bytes Stores)

variable {src dst : Witness} {le : Bool} {h k t : Bytes} {i j n m shift : Nat} {xs : Cells}

theorem converted (apart : src.view.buffer ≠ dst.view.buffer)
    (same : big src.view.element = big dst.view.element)
    (input : Sampled src le h xs i n) (shift : Nat) :
    ∃ t, Converted src dst le shift i n h t ∧ Stored dst le shift i n xs h t := by
  induction n generalizing i h with
  | zero =>
    exact ⟨h,.done,fun _ _ _ => rfl,fun _ lo hi => False.elim (Nat.not_lt_of_le lo hi),
      fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨lt,read⟩ := input i (Nat.le_refl _) (Nat.lt_add_of_pos_right (Nat.succ_pos n))
    rw [same_scalar same] at read
    obtain ⟨word,nan,enc,dec⟩ := encoded dst.view.element lt
    let k := (lane dst.view le (shift+i)).write word h
    have store : Stores (lane dst.view le (shift+i)) word h k :=
      (lane dst.view le (shift+i)).stores word h
    have total : i+1+n = i+(n+1) := by rw [Nat.add_assoc,Nat.add_comm 1]
    have rest : Sampled src le k xs (i+1) n := by
      intro j lo hi
      rw [total] at hi
      obtain ⟨small,before⟩ := input j (Nat.le_of_succ_le lo) hi
      refine ⟨small,Eq.trans ?_ before⟩
      exact congrArg (format src.view.element).decode
        (store.framed (b:=lane src.view le j) (.inl (Ne.symm apart)))
    obtain ⟨d,done,written⟩ := ih rest
    refine ⟨d,.next read enc store done,?_,?_,?_⟩
    · intro id separate pos
      exact (written.elsewhere id separate pos).trans (store.outside id pos (.inl separate))
    · intro j lo hi
      rcases Nat.eq_or_lt_of_le lo with eq | tail
      · subst j
        have before : shift+i < shift+(i+1) := Nat.add_lt_add_left (Nat.lt_succ_self _) _
        rw [written.outside _ (.inl before)]
        exact main_read enc dec store
      · rw [← total] at hi
        exact written.value j tail hi
    · intro j off
      cases off with
      | inl before =>
        have early := Nat.lt_trans before (Nat.add_lt_add_left (Nat.lt_succ_self i) shift)
        rw [written.outside _ (.inl early)]
        exact independent store (Nat.ne_of_gt before)
      | inr after =>
        have lt := Nat.lt_of_lt_of_le
          (Nat.add_lt_add_left (Nat.lt_add_of_pos_right (Nat.succ_pos n)) shift) after
        rw [← total] at after
        rw [written.outside _ (.inr after)]
        exact independent store (Nat.ne_of_lt lt)

inductive Route (src dst : Witness) (le : Bool) (shift n m : Nat) : Bytes → Bytes → Prop where
  | same {h t : Bytes} : Copied src dst shift n m h t → Route src dst le shift n m h t
  | cast {h t : Bytes} : src.view.element ≠ dst.view.element → Converted src dst le shift 0 n h t →
      Route src dst le shift n m h t

theorem transfer (apart : src.view.buffer ≠ dst.view.buffer)
    (same : big src.view.element = big dst.view.element)
    (source : src.length = some n) (target : dst.length = some m) (room : shift + n ≤ m)
    (input : Sampled src le h xs 0 n) :
    ∃ t, Route src dst le shift n m h t ∧ Stored dst le shift 0 n xs h t := by
  by_cases equal : src.view.element = dst.view.element
  · have raw := TypedArrays.Transfer.copied equal source target room h
    refine ⟨_,.same raw,fun _ ne => raw.separate ne,?_,?_⟩
    · intro j lo hi
      rw [Nat.zero_add] at hi
      have read := (input j lo (by rw [Nat.zero_add];exact hi)).2
      rw [same_scalar same] at read
      rw [readAt,raw.lane le hi]
      rw [readAt,equal] at read
      exact read
    · intro k away
      rw [Nat.add_zero,Nat.zero_add] at away
      exact congrArg (format dst.view.element).decode (raw.stable le away)
  · obtain ⟨t,cast,done⟩ := converted apart same input shift
    exact ⟨t,.cast equal cast,done⟩
end JsProof.Test262.TypedRABOrigin
