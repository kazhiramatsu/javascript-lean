import ObjectArrayBlock

/-! Array exotic indexed writes with the original object as receiver.
This is the admissible data-property branch of §10.4.2.1. The optional
length extension takes place after the ordinary definition succeeds. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Arrays
open Assign

-- Caller has excluded the length key and own or inherited setters.
def writeElement (o : Object) (n : Nat) (w : Bool) (k : Key) (v : Value) :
    Bool × Object :=
  if eligible n k && !w then (false,o)
  else match o.replacement k v with
  | none => (false,o)
  | some d =>
    let next := o.put k d
    if eligible n k then (true,withLength next (k.arrayIndex.getD 0 + 1) true)
    else (true,next)

variable {o after : Object} {k q : Key} {n i : Nat} {w : Bool} {v : Value}
  {d : Descriptor}

theorem write_past_locked (o : Object) (v : Value) (idx : k.arrayIndex = some i)
    (large : n ≤ i) : writeElement o n false k v = (false,o) := by
  rw [writeElement,eligible_iff.mpr ⟨i,idx,large⟩]
  rfl

theorem write_denied (n : Nat) (w : Bool) (no : o.replacement k v = none) :
    writeElement o n w k v = (false,o) := by
  rw [writeElement,no]
  split <;> rfl

theorem write_existing (w : Bool) (inside : eligible n k = false)
    (yes : o.replacement k v = some d) : writeElement o n w k v = (true,o.put k d) := by
  rw [writeElement,inside,yes]
  rfl

theorem write_extend (idx : k.arrayIndex = some i) (large : n ≤ i)
    (yes : o.replacement k v = some d) :
    writeElement o n true k v = (true,withLength (o.put k d) (i + 1) true) := by
  rw [writeElement,eligible_iff.mpr ⟨i,idx,large⟩,yes,idx]
  rfl

theorem write_refused (reject : writeElement o n w k v = (false,after)) : after = o := by
  rw [writeElement] at reject
  split at reject
  · cases reject; rfl
  · split at reject
    · cases reject; rfl
    · dsimp only at reject
      split at reject <;> cases reject

theorem write_changed (ok : writeElement o n w k v = (true,after)) :
    ∃ d, o.replacement k v = some d ∧
      ((eligible n k = false ∧ after = o.put k d) ∨
       ∃ i, k.arrayIndex = some i ∧ n ≤ i ∧ w = true ∧
          after = withLength (o.put k d) (i+1) true) := by
  rw [writeElement] at ok
  split at ok
  · cases ok
  · next allowed =>
    split at ok
    · cases ok
    · next desc =>
      dsimp only at ok
      refine ⟨_,desc,?_⟩
      split at ok
      · next high =>
        obtain ⟨i,idx,large⟩ := eligible_iff.mp high
        rw [idx] at ok
        cases ok
        have allowed' : w = true := by
          cases w with
          | false => exact False.elim (allowed (by rw [high]; rfl))
          | true => rfl
        exact Or.inr ⟨i,idx,large,allowed',rfl⟩
      · next low =>
        cases ok
        exact Or.inl ⟨Bool.eq_false_iff.mpr low,rfl⟩

theorem write_readback (ok : writeElement o n w k v = (true,after)) :
    after.own k = o.replacement k v := by
  obtain ⟨d,desc,effect⟩ := write_changed ok
  rw [desc]
  rcases effect with ⟨_,rfl⟩ | ⟨_,idx,_,_,rfl⟩
  · exact o.own_put k d
  · rw [length_frame _ _ _ (index_ne_length idx),Object.own_put]

theorem write_frame (other : q ≠ k) (notLength : q ≠ lengthKey)
    (ok : writeElement o n w k v = (true,after)) : after.own q = o.own q := by
  obtain ⟨_,_,effect⟩ := write_changed ok
  rcases effect with ⟨_,rfl⟩ | ⟨_,_,_,_,rfl⟩
  · exact o.own_put_other other _
  · rw [length_frame _ _ _ notLength,Object.own_put_other _ other]

theorem write_length (ne : k ≠ lengthKey) (old : lengthOf o = some (n,w))
    (ok : writeElement o n w k v = (true,after)) :
    lengthOf after = some (if eligible n k then k.arrayIndex.getD 0 + 1 else n,w) := by
  obtain ⟨_,_,effect⟩ := write_changed ok
  rcases effect with ⟨low,rfl⟩ | ⟨_,idx,large,rfl,rfl⟩
  · rw [low,ite_eq_right Bool.false_ne_true,lengthOf,Object.own_put_other _ (Ne.symm ne)]
    exact old
  · rw [ite_eq_left (eligible_iff.mpr ⟨_,idx,large⟩),idx]
    exact length_read _ true (index_bound idx)

theorem Fits.write (fits : Fits o n) (ok : writeElement o n w k v = (true,after)) :
    Fits after (if eligible n k then k.arrayIndex.getD 0 + 1 else n) := by
  obtain ⟨_,_,effect⟩ := write_changed ok
  intro q j e found key
  rcases effect with ⟨low,rfl⟩ | ⟨i,idx,large,_,rfl⟩
  · rw [low,ite_eq_right Bool.false_ne_true]
    by_cases same : q = k
    · subst q
      apply Nat.lt_of_not_ge
      intro ge
      have high := eligible_iff.mpr ⟨_,key,ge⟩
      rw [low] at high
      cases high
    · rw [Object.own_put_other _ same] at found
      exact fits q j e found key
  · rw [ite_eq_left (eligible_iff.mpr ⟨_,idx,large⟩),idx]
    by_cases same : q = k
    · subst q
      rw [idx] at key
      cases key
      exact Nat.lt_succ_self _
    · rw [length_frame _ _ _ (index_ne_length key),Object.own_put_other _ same] at found
      exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt (fits q j e found key)) large)

end JsProof.Objects.Arrays
