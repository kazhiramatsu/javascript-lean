import ObjectArrayLength

/-! The decreasing-index deletion phase of ArraySetLength. Only present
keys are visited. Rejection commits the strictly earlier deletions and
restores length to one past the blocking element. The descriptor here is
a value-only update of a writable length, as used by [[Set]]. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Arrays
open Assign

def eligible (n : Nat) (k : Key) : Bool :=
  k.arrayIndex.any (fun i => decide (n ≤ i))

def deletions (o : Object) (n : Nat) : List Key :=
  o.ownKeys.reverse.filter (eligible n)

def eraseAll : Object → List Key → Object
  | o, [] => o
  | o, k :: ks => eraseAll (o.erase k) ks

def prune : Object → List Key → Bool × Object
  | o, [] => (true,o)
  | o, k :: ks =>
    if (o.own k).any (fun d => !d.configurable) then
      (false,withLength o (k.arrayIndex.getD 0 + 1) true)
    else prune (o.erase k) ks

def resize (o : Object) (old n : Nat) : Bool × Object :=
  let first := withLength o n true
  if old ≤ n then (true,first) else prune first (deletions o n)

variable {o after : Object} {k : Key} {i old n : Nat} {ks : List Key}

theorem eligible_iff : eligible n k = true ↔ ∃ i, k.arrayIndex = some i ∧ n ≤ i := by
  unfold eligible
  cases k.arrayIndex with
  | none =>
    constructor
    · intro h; cases h
    · rintro ⟨_,h,_⟩; cases h
  | some i =>
    constructor
    · intro h; exact ⟨i,rfl,of_decide_eq_true h⟩
    · rintro ⟨_,⟨⟩,ineq⟩; exact decide_eq_true ineq

theorem mem_deletions : k ∈ deletions o n ↔
    (o.own k).isSome = true ∧ ∃ i, k.arrayIndex = some i ∧ n ≤ i := by
  rw [deletions,List.mem_filter,List.mem_reverse,Object.mem_ownKeys,eligible_iff]

private theorem append_last {R : Key → Key → Prop} {x : Key} {xs : List Key}
    (order : xs.Pairwise R) (tail : ∀ y ∈ xs, R y x) :
    (xs ++ [x]).Pairwise R := by
  induction order with
  | nil => exact .cons (by intro _ h; cases h) .nil
  | @cons q qs first _ ih =>
    refine .cons ?_ (ih (fun y h => tail y (.tail _ h)))
    intro z found
    rcases List.mem_append.mp found with prior | last
    · exact first z prior
    · cases List.mem_singleton.mp last
      exact tail q (.head _)

private theorem reverse_keys {R : Key → Key → Prop} {xs : List Key}
    (order : xs.Pairwise R) : xs.reverse.Pairwise (fun a b => R b a) := by
  induction order with
  | nil => exact .nil
  | cons first _ ih =>
    rw [List.reverse_cons]
    exact append_last ih (fun z found => first z (List.mem_reverse.mp found))

private theorem filter_keys {R : Key → Key → Prop} {xs : List Key}
    (p : Key → Bool) (order : xs.Pairwise R) : (xs.filter p).Pairwise R := by
  induction order with
  | nil => exact .nil
  | cons first _ ih =>
    rw [List.filter_cons]
    split
    · exact .cons (fun z found => first z (List.mem_filter.mp found).1) ih
    · exact ih

theorem deletions_descending (o : Object) (n : Nat) :
    (deletions o n).Pairwise (fun a b => b.rank ≤ a.rank) :=
  filter_keys _ (reverse_keys o.ownKeys_sorted)

theorem deletions_unique (unique : o.Unique) (n : Nat) :
    (deletions o n).Nodup := by
  apply filter_keys
  exact (reverse_keys (Object.ownKeys_unique unique)).imp (fun h => Ne.symm h)

theorem eraseAll_preserves (o : Object) (skip : k ∉ ks) :
    (eraseAll o ks).own k = o.own k := by
  induction ks generalizing o with
  | nil => rfl
  | cons q qs ih =>
    have ne : k ≠ q := fun eq => skip (List.mem_cons.mpr (.inl eq))
    rw [eraseAll,ih _ (fun h => skip (List.mem_cons.mpr (.inr h))),Object.own_erase_other _ ne]

theorem eraseAll_removed (o : Object) (hit : k ∈ ks) :
    (eraseAll o ks).own k = none := by
  induction ks generalizing o with
  | nil => cases hit
  | cons q qs ih =>
    rw [eraseAll]
    by_cases later : k ∈ qs
    · exact ih _ later
    · have same := (List.mem_cons.mp hit).resolve_right later
      subst q
      rw [eraseAll_preserves _ later,Object.own_erase]

theorem prune_success (ok : prune o ks = (true,after)) : after = eraseAll o ks := by
  induction ks generalizing o with
  | nil => cases ok; rfl
  | cons q qs ih =>
    rw [prune] at ok
    split at ok
    · cases ok
    · exact ih ok

theorem prune_blocked (fail : prune o ks = (false,after)) :
    ∃ front q back d, ks = front ++ q :: back ∧
      (eraseAll o front).own q = some d ∧ d.configurable = false ∧
      after = withLength (eraseAll o front) (q.arrayIndex.getD 0 + 1) true := by
  induction ks generalizing o with
  | nil => cases fail
  | cons q qs ih =>
    rw [prune] at fail
    split at fail
    · next h =>
      cases fail
      cases desc : o.own q with
      | none => rw [desc] at h; cases h
      | some d =>
        rw [desc] at h
        exact ⟨[],q,qs,d,rfl,desc,by change (!d.configurable) = true at h; rwa [Bool.not_eq_true'] at h,rfl⟩
    · obtain ⟨front,k,back,d,keys,own,blocked,final⟩ := ih fail
      exact ⟨q :: front,k,back,d,by rw [keys,List.cons_append],own,blocked,final⟩

theorem resize_grow (grow : old ≤ n) (o : Object) :
    resize o old n = (true,withLength o n true) :=
  ite_eq_left grow

theorem resize_shrink (decrease : n < old) (ok : resize o old n = (true,after)) :
    after = eraseAll (withLength o n true) (deletions o n) := by
  rw [resize,ite_eq_right (Nat.not_le_of_lt decrease)] at ok
  exact prune_success ok

theorem resize_length (small : n ≤ maxLength) (ok : resize o old n = (true,after)) :
    lengthOf after = some (n,true) := by
  rcases (Nat.lt_or_ge n old).symm with grow | shrink
  · rw [resize_grow grow] at ok
    cases ok
    exact length_read o true small
  · rw [resize_shrink shrink ok,lengthOf,eraseAll_preserves]
    · exact length_read o true small
    · intro hit
      obtain ⟨_,idx,_⟩ := (mem_deletions.mp hit).2
      cases idx

theorem resize_frame (skip : k ≠ lengthKey) (keep : eligible n k = false)
    (ok : resize o old n = (true,after)) : after.own k = o.own k := by
  rcases (Nat.lt_or_ge n old).symm with grow | shrink
  · rw [resize_grow grow] at ok
    cases ok
    exact length_frame _ _ _ skip
  · rw [resize_shrink shrink ok,eraseAll_preserves,length_frame _ _ _ skip]
    intro hit
    have yes := eligible_iff.mpr (mem_deletions.mp hit).2
    rw [keep] at yes
    cases yes

theorem Fits.resize (fits : Fits o old) (ok : Arrays.resize o old n = (true,after)) :
    Fits after n := by
  rcases (Nat.lt_or_ge n old).symm with grow | shrink
  · rw [resize_grow grow] at ok
    cases ok
    exact fits.extend grow true
  · intro q j d desc idx
    rw [resize_shrink shrink ok] at desc
    by_cases found : q ∈ deletions o n
    · rw [eraseAll_removed _ found] at desc; cases desc
    · rw [eraseAll_preserves _ found,length_frame _ _ _ (index_ne_length idx)] at desc
      exact Nat.lt_of_not_ge (fun large =>
        found (mem_deletions.mpr ⟨by rw [desc]; rfl,j,idx,large⟩))

theorem resize_blocked (fail : resize o old n = (false,after)) :
    n < old ∧ ∃ front q back d i,
      deletions o n = front ++ q :: back ∧
      q.arrayIndex = some i ∧ n ≤ i ∧
      (eraseAll (withLength o n true) front).own q = some d ∧
      d.configurable = false ∧
      after = withLength (eraseAll (withLength o n true) front) (i + 1) true ∧
      lengthOf after = some (i + 1,true) := by
  rw [resize] at fail
  split at fail
  · cases fail
  · next less =>
    obtain ⟨front,q,back,d,keys,own,blocked,final⟩ := prune_blocked fail
    have hit : q ∈ deletions o n := by
      rw [keys]
      exact List.mem_append.mpr (.inr (.head _))
    obtain ⟨i,idx,low⟩ := (mem_deletions.mp hit).2
    rw [idx] at final
    refine ⟨Nat.lt_of_not_ge less,front,q,back,d,i,keys,idx,low,own,blocked,final,?_⟩
    rw [final]
    exact length_read _ _ (index_bound idx)

end JsProof.Objects.Arrays
