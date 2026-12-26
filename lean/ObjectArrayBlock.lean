import ObjectArrayTrim

/-! Postconditions for the failure branch of ArraySetLength. A blocker
is retained together with all lower indices, all string and symbol
properties other than length, and the new index bound. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Arrays
open Assign

variable {o after : Object} {k : Key} {i old n : Nat}

theorem index_rank (idx : k.arrayIndex = some i) : k.rank = i := by
  cases k with
  | string units => rw [Key.rank,idx]; rfl
  | symbol _ => cases idx

private theorem split_order {front back : List Key} {q : Key}
    (order : (front ++ q :: back).Pairwise (fun a b => b.rank ≤ a.rank)) :
    (∀ a ∈ front, q.rank ≤ a.rank) ∧ (∀ b ∈ back, b.rank ≤ q.rank) := by
  induction front with
  | nil =>
    cases order with
    | cons first _ => exact ⟨fun _ h => (by cases h),first⟩
  | cons a as ih =>
    cases order with
    | cons first tail =>
      obtain ⟨pre,post⟩ := ih tail
      refine ⟨?_,post⟩
      intro x hit
      cases hit with
      | head => exact first q (List.mem_append.mpr (.inr (.head _)))
      | tail _ found => exact pre x found

theorem resize_partial (fail : resize o old n = (false,after)) :
    ∃ (q : Key) (i : Nat) (d : Descriptor), q.arrayIndex = some i ∧ n ≤ i ∧ d.configurable = false ∧
      o.own q = some d ∧ after.own q = some d ∧ lengthOf after = some (i+1,true) ∧
      Fits after (i+1) ∧
      (∀ k, k ≠ lengthKey → eligible i k = false → after.own k = o.own k) ∧
      (∀ k, eligible (i+1) k = true → after.own k = none) := by
  obtain ⟨_,front,q,back,d,i,keys,idx,low,own,blocked,final,len⟩ := resize_blocked fail
  have order := deletions_descending o n
  rw [keys] at order
  obtain ⟨prior,later⟩ := split_order order
  have rank := index_rank idx
  have higher (k : Key) (large : eligible (i+1) k = true) : after.own k = none := by
    obtain ⟨j,index,gt⟩ := eligible_iff.mp large
    rw [final,length_frame _ _ _ (index_ne_length index)]
    by_cases hit : k ∈ front
    · exact eraseAll_removed _ hit
    · rw [eraseAll_preserves _ hit,length_frame _ _ _ (index_ne_length index)]
      cases desc : o.own k with
      | none => rfl
      | some d =>
        have inAll : k ∈ deletions o n :=
          mem_deletions.mpr ⟨by rw [desc]; rfl,j,index,Nat.le_trans low (Nat.le_of_lt gt)⟩
        rw [keys] at inAll
        have late := (List.mem_append.mp inAll).resolve_left hit
        have bound : k.rank ≤ q.rank := by
          cases late with
          | head => exact Nat.le_refl _
          | tail _ rest => exact later k rest
        rw [rank,index_rank index] at bound
        exact False.elim (Nat.not_le_of_lt gt bound)
  refine ⟨q,i,d,idx,low,blocked,?_,?_,len,?_,?_,higher⟩
  · have skipped : q ∉ front := by
      intro hit
      rw [eraseAll_removed _ hit] at own
      cases own
    rw [eraseAll_preserves _ skipped,length_frame _ _ _ (index_ne_length idx)] at own
    exact own
  · rw [final,length_frame _ _ _ (index_ne_length idx)]
    exact own
  · intro k j data found index
    apply Nat.lt_of_not_ge
    intro large
    rw [higher k (eligible_iff.mpr ⟨j,index,large⟩)] at found
    cases found
  · intro k ne keep
    rw [final,length_frame _ _ _ ne]
    by_cases hit : k ∈ front
    · have inAll : k ∈ deletions o n := by rw [keys]; exact List.mem_append.mpr (.inl hit)
      obtain ⟨j,index,_⟩ := (mem_deletions.mp inAll).2
      have bound := prior k hit
      rw [rank,index_rank index] at bound
      have yes := eligible_iff.mpr ⟨j,index,bound⟩
      rw [keep] at yes
      cases yes
    · rw [eraseAll_preserves _ hit,length_frame _ _ _ ne]

end JsProof.Objects.Arrays
