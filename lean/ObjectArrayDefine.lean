import ObjectArrayWrite

/-! Indexed [[DefineOwnProperty]] after descriptor validation. Unlike
[[Set]], defining an own property need not consult inherited setters and
can install accessor descriptors. A locked length blocks extension only. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Arrays
open Assign

def defineSlot (o : Object) (n : Nat) (w : Bool) (k : Key) (d : Descriptor) : Option Object :=
  if eligible n k then
    if w then some (withLength (o.put k d) (k.arrayIndex.getD 0 + 1) true) else none
  else some (o.put k d)

variable {o t : Object} {i n : Nat} {w : Bool} {k q : Key} {d : Descriptor}

theorem locked_slot (o : Object) (d : Descriptor) (idx : k.arrayIndex = some i) (large : n ≤ i) :
    defineSlot o n false k d = none := by
  rw [defineSlot,eligible_iff.mpr ⟨i,idx,large⟩]
  rfl

theorem define_slot_iff :
    defineSlot o n w k d = some t ↔
      (eligible n k = false ∧ t = o.put k d) ∨
      ∃ i, k.arrayIndex = some i ∧ n ≤ i ∧ w = true ∧
        t = withLength (o.put k d) (i+1) true := by
  rw [defineSlot]
  constructor
  · intro ok
    split at ok
    · next high =>
      obtain ⟨i,idx,large⟩ := eligible_iff.mp high
      rw [idx] at ok
      split at ok
      · next unlocked => cases ok; exact .inr ⟨i,idx,large,unlocked,rfl⟩
      · cases ok
    · next low => cases ok; exact .inl ⟨Bool.eq_false_iff.mpr low,rfl⟩
  · rintro (⟨low,rfl⟩|⟨i,idx,large,rfl,rfl⟩)
    · rw [low]; rfl
    · rw [eligible_iff.mpr ⟨i,idx,large⟩,idx]; rfl

theorem defined_slot (ok : defineSlot o n w k d = some t) : t.own k = some d := by
  rcases define_slot_iff.mp ok with ⟨_,rfl⟩|⟨i,idx,_,_,rfl⟩
  · exact Object.own_put _ _ _
  · rw [length_frame _ _ _ (index_ne_length idx),Object.own_put]

theorem defined_frame (ok : defineSlot o n w k d = some t)
    (other : q ≠ k) (notLength : q ≠ lengthKey) : t.own q = o.own q := by
  rcases define_slot_iff.mp ok with ⟨_,rfl⟩|⟨_,_,_,_,rfl⟩
  · exact Object.own_put_other _ other _
  · rw [length_frame _ _ _ notLength,Object.own_put_other _ other]

theorem defined_length (ok : defineSlot o n w k d = some t) (idx : k.arrayIndex = some i)
    (old : lengthOf o = some (n,w)) : lengthOf t = some (max n (i+1),w) := by
  rcases define_slot_iff.mp ok with ⟨low,rfl⟩|⟨j,idx',large,rfl,rfl⟩
  · have small : i+1 ≤ n := Nat.lt_of_not_le (fun ge =>
      Bool.noConfusion (low.symm.trans (eligible_iff.mpr ⟨i,idx,ge⟩)))
    rw [Nat.max_eq_left small,lengthOf,Object.own_put_other _ (Ne.symm (index_ne_length idx))]
    exact old
  · have eq := Option.some.inj (idx'.symm.trans idx)
    subst j
    rw [Nat.max_eq_right (Nat.le_succ_of_le large)]
    exact length_read _ _ (index_bound idx)

end JsProof.Objects.Arrays
