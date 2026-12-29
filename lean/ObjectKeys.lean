import ObjectModel

/- ECMA-262 (2025) 10.1.11.1. A canonical decimal array index precedes
   all other string keys. Equal ranks retain insertion order. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects
open JsProof.Values

private def digits (n : Nat) : Text → Option Nat
  | [] => some n
  | u :: rest =>
    if 48 ≤ u ∧ u ≤ 57 then
      let next := 10*n + (u-48)
      if next < 4294967295 then digits next rest else none
    else none

def Key.arrayIndex : Key → Option Nat
  | .symbol _ => none
  | .string [] => none
  | .string (u :: rest) =>
    if u = 48 ∧ rest = [] then some 0
    else if 49 ≤ u ∧ u ≤ 57 then digits (u-48) rest else none

def Key.rank (k : Key) : Nat :=
  match k with
  | .symbol _ => 4294967296
  | .string _ => k.arrayIndex.getD 4294967295

private def insert (k : Key) : List Key → List Key
  | [] => [k]
  | q :: qs => if k.rank ≤ q.rank then k :: q :: qs else q :: insert k qs

private def ordered : List Key → List Key
  | [] => []
  | k :: ks => insert k (ordered ks)

def Object.ownKeys (o : Object) := ordered o.creationOrder


-- The recognized grammar is zero or a nonzero digit followed by
-- decimal code units. In particular "-0", "01" and 2^32-1 are names.
inductive DecimalTail : Nat → Text → Nat → Prop where
  | done : DecimalTail n [] n
  | more : 48 ≤ u → u ≤ 57 → DecimalTail (10*n+(u-48)) rest m →
      DecimalTail n (u :: rest) m

theorem DecimalTail.lower {n m : Nat} {t : Text} (path : DecimalTail n t m) : n ≤ m := by
  induction path with
  | done => exact Nat.le_refl _
  | more _ _ _ ih =>
    apply Nat.le_trans _ ih
    apply Nat.le_trans _ (Nat.le_add_right _ _)
    exact Nat.le_mul_of_pos_left _ (by decide)

private theorem digits_iff {t : Text} {n m : Nat} (small : n < 4294967295) :
    digits n t = some m ↔ DecimalTail n t m ∧ m < 4294967295 := by
  induction t generalizing n with
  | nil =>
    constructor
    · intro h; cases h; exact ⟨.done,small⟩
    · rintro ⟨path,_⟩; cases path; rfl
  | cons u t ih =>
    simp only [digits]
    constructor
    · intro eq
      split at eq
      next valid =>
        split at eq
        next bound =>
          obtain ⟨path,lt⟩ := (ih bound).mp eq
          exact ⟨.more valid.1 valid.2 path,lt⟩
        · cases eq
      · cases eq
    · rintro ⟨path,lt⟩
      cases path with
      | more lo hi rest =>
        have bound := Nat.lt_of_le_of_lt rest.lower lt
        rw [ite_eq_left (And.intro lo hi),ite_eq_left bound]
        exact (ih bound).mpr ⟨rest,lt⟩

def Key.IsArrayIndex (key : Key) (n : Nat) : Prop :=
  n < 4294967295 ∧ match key with
  | .string (u :: rest) =>
    (u = 48 ∧ rest = [] ∧ n = 0) ∨ (49 ≤ u ∧ u ≤ 57 ∧ DecimalTail (u-48) rest n)
  | _ => False

theorem Key.arrayIndex_iff (key : Key) (n : Nat) :
    key.arrayIndex = some n ↔ key.IsArrayIndex n := by
  cases key with
  | symbol => exact ⟨fun h => (by cases h),fun h => False.elim h.2⟩
  | string s =>
    cases s with
    | nil => exact ⟨fun h => (by cases h),fun h => False.elim h.2⟩
    | cons u t =>
      simp only [Key.arrayIndex,Key.IsArrayIndex]
      constructor
      · intro eq
        split at eq
        next zero =>
          cases eq
          exact ⟨by decide,.inl ⟨zero.1,zero.2,rfl⟩⟩
        next =>
          split at eq
          next valid =>
            have small := Nat.lt_of_le_of_lt (Nat.sub_le u 48)
              (Nat.lt_of_le_of_lt valid.2 (by decide : 57 < 4294967295))
            obtain ⟨path,lt⟩ := (digits_iff small).mp eq
            exact ⟨lt,.inr ⟨valid.1,valid.2,path⟩⟩
          · cases eq
      · rintro ⟨lt,zero|more⟩
        · rw [ite_eq_left (And.intro zero.1 zero.2.1),zero.2.2]
        · have bad : ¬ (u = 48 ∧ t = []) := fun z =>
            Nat.ne_of_gt (show 48 < u from more.1) z.1
          have small := Nat.lt_of_le_of_lt more.2.2.lower lt
          rw [ite_eq_right bad,ite_eq_left (And.intro more.1 more.2.1)]
          exact (digits_iff small).mpr ⟨more.2.2,lt⟩

private theorem mem_insert (k q : Key) (ks : List Key) :
    q ∈ insert k ks ↔ q = k ∨ q ∈ ks := by
  induction ks with
  | nil => exact List.mem_cons
  | cons a rest ih =>
    rw [insert]
    split
    · exact List.mem_cons
    · rw [List.mem_cons,ih,List.mem_cons]
      constructor
      · rintro (first|second|other)
        · exact .inr (.inl first)
        · exact .inl second
        · exact .inr (.inr other)
      · rintro (first|second|other)
        · exact .inr (.inl first)
        · exact .inl second
        · exact .inr (.inr other)

private theorem mem_ordered (q : Key) (ks : List Key) :
    q ∈ ordered ks ↔ q ∈ ks := by
  induction ks with
  | nil => rfl
  | cons a rest ih => rw [ordered,mem_insert,ih,List.mem_cons]

private def Sorted (ks : List Key) := ks.Pairwise (fun a b => a.rank ≤ b.rank)

private theorem sorted_insert (k : Key) {ks : List Key} (sorted : Sorted ks) :
    Sorted (insert k ks) := by
  induction ks with
  | nil => exact .cons (fun _ h => by cases h) .nil
  | cons a rest ih =>
    obtain ⟨low,tail⟩ := List.pairwise_cons.mp sorted
    rw [insert]
    split
    next le =>
      apply List.pairwise_cons.mpr
      refine ⟨?_,sorted⟩
      intro b mem
      rcases List.mem_cons.mp mem with rfl|m
      · exact le
      · exact Nat.le_trans le (low b m)
    next gt =>
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih tail⟩
      intro b mem
      rcases (mem_insert _ _ _).mp mem with rfl|m
      · exact Nat.le_of_lt (Nat.lt_of_not_ge gt)
      · exact low b m

private theorem filter_insert (k : Key) (r : Nat) (ks : List Key) :
    (insert k ks).filter (fun x => decide (x.rank = r)) =
      if k.rank = r then k :: ks.filter (fun x => decide (x.rank = r))
      else ks.filter (fun x => decide (x.rank = r)) := by
  induction ks with
  | nil => simp only [insert,List.filter_cons,decide_eq_true_eq]
  | cons a rest ih =>
    rw [insert]
    split
    · simp only [List.filter_cons,decide_eq_true_eq]
    next gt =>
      by_cases same : k.rank = r
      · subst r
        have diff : a.rank ≠ k.rank := fun eq => gt (Nat.le_of_eq eq.symm)
        simp only [List.filter_cons,decide_eq_true_eq,ite_eq_right diff,ih,ite_true]
      · simp only [List.filter_cons,decide_eq_true_eq,ite_eq_right same,ih]

private theorem unique_insert (k : Key) {ks : List Key} (unique : ks.Nodup) (absent : k ∉ ks) :
    (insert k ks).Nodup := by
  induction ks with
  | nil => exact .cons (fun _ h => by cases h) .nil
  | cons a rest ih =>
    rw [insert]
    split
    · exact List.nodup_cons.mpr ⟨absent,unique⟩
    · obtain ⟨notin,tail⟩ := List.nodup_cons.mp unique
      refine List.nodup_cons.mpr ⟨?_,ih tail (fun h => absent (.tail _ h))⟩
      intro mem
      rcases (mem_insert _ _ _).mp mem with rfl|m
      · exact absent (.head _)
      · exact notin m

theorem Object.mem_ownKeys (o : Object) (k : Key) :
    k ∈ o.ownKeys ↔ (o.own k).isSome = true :=
  (mem_ordered k _).trans (o.mem_creationOrder k)

/-- A literal whose keys are already in rank order is a fixed point.
This applies even when several ordinary string keys have equal rank. -/
theorem Object.ownKeys_of_ordered (o : Object)
    (h : o.creationOrder.Pairwise (fun a b => a.rank ≤ b.rank)) :
    o.ownKeys = o.creationOrder := by
  unfold ownKeys
  revert h
  induction o.creationOrder with
  | nil => exact fun _ => rfl
  | cons k ks ih =>
    intro h
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp h
    rw [ordered,ih tail]
    cases ks with
    | nil => rfl
    | cons q qs => exact ite_eq_left (first q (List.mem_cons_self ..))

theorem Object.ownKeys_sorted (o : Object) :
    o.ownKeys.Pairwise (fun a b => a.rank ≤ b.rank) := by
  unfold ownKeys
  induction o.creationOrder with
  | nil => exact .nil
  | cons k _ ih => exact sorted_insert k ih

theorem Object.ownKeys_stable (o : Object) (rank : Nat) :
    o.ownKeys.filter (fun k => decide (k.rank = rank)) =
      o.creationOrder.filter (fun k => decide (k.rank = rank)) := by
  unfold ownKeys
  induction o.creationOrder with
  | nil => rfl
  | cons k ks ih => simp only [ordered,filter_insert,ih,List.filter_cons,decide_eq_true_eq]

theorem Object.ownKeys_unique {o : Object} (unique : o.Unique) : o.ownKeys.Nodup := by
  unfold ownKeys
  unfold Unique at unique
  generalize o.creationOrder = keys at unique ⊢
  induction keys with
  | nil => exact .nil
  | cons k ks ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp unique
    exact unique_insert k (ih tail) (fun m => absent ((mem_ordered _ _).mp m))

end JsProof.Objects
