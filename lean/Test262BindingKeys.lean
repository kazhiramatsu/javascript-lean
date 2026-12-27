import Test262BindingState

/-!
OrdinaryOwnPropertyKeys (ECMA-262 §10.1.11.1). The heap stores
descriptors in creation order. Sort the numeric indices, then retain
creation order within string keys and within symbol keys.
-/
set_option backward.match.sparseCases false
namespace JsProof.Test262.Destructuring

abbrev Entry := Key × Field

def Key.rank : Key → Nat
  | .index n => min n 4294967295
  | .name _ => 4294967295
  | .symbol _ => 4294967296

def insertKey (x : Entry) : Fields → Fields
  | [] => [x]
  | y :: ys =>
    if x.1.rank ≤ y.1.rank then x :: y :: ys else y :: insertKey x ys

def ordered : Fields → Fields
  | [] => []
  | x :: xs => insertKey x (ordered xs)

theorem insert_perm (x : Entry) (xs : Fields) : (insertKey x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    rw [insertKey]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

theorem ordered_perm (xs : Fields) : (ordered xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (insert_perm x (ordered xs)).trans (.cons x ih)

def Ranked (xs : Fields) := xs.Pairwise (fun a b => a.1.rank ≤ b.1.rank)

theorem insert_ranked (x : Entry) {xs : Fields} (sorted : Ranked xs) :
    Ranked (insertKey x xs) := by
  induction xs with
  | nil => exact .cons (fun _ h => nomatch h) .nil
  | cons y ys ih =>
    obtain ⟨before,rest⟩ := List.pairwise_cons.mp sorted
    rw [insertKey]
    split
    · rename_i xy
      apply List.pairwise_cons.mpr
      refine ⟨?_,sorted⟩
      intro z h
      cases List.mem_cons.mp h with
      | inl eq => subst z; exact xy
      | inr hx => exact Nat.le_trans xy (before _ hx)
    · rename_i yx
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih rest⟩
      intro z h
      cases List.mem_cons.mp ((insert_perm x ys).mem_iff.mp h) with
      | inl eq => subst z; exact Nat.le_of_lt (Nat.lt_of_not_le yx)
      | inr hx => exact before _ hx

theorem ordered_ranked (xs : Fields) : Ranked (ordered xs) := by
  induction xs with
  | nil => exact .nil
  | cons x _ ih => exact insert_ranked x ih

def atRank (rank : Nat) : Fields → Fields
  | [] => []
  | x :: xs => if x.1.rank = rank then x :: atRank rank xs else atRank rank xs

theorem insert_stable (x : Entry) (r : Nat) (xs : Fields) :
    atRank r (insertKey x xs) = atRank r (x :: xs) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [insertKey]
    split
    · rfl
    · rename_i later
      rw [atRank, ih]
      by_cases hx : x.1.rank = r
      · have hy : y.1.rank ≠ r := fun eq => later (Nat.le_of_eq (hx.trans eq.symm))
        simp only [atRank, hx, hy, ite_true, ite_false]
      · simp only [atRank, hx, ite_false]

theorem ordered_stable (r : Nat) (xs : Fields) :
    atRank r (ordered xs) = atRank r xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [ordered, insert_stable]
    simp only [atRank, ih]

end JsProof.Test262.Destructuring
