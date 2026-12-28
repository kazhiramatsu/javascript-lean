import Test262ArrayRatingsBlocks

/-!
Partitioning runs before expansion gives the same row sequence as
expanding first. This permits constant work per homogeneous block in
the final kernel reductions, without a length cutoff.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayRatings
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ArraySort.Ratings (Grade group buckets ranked stable_payload sortedRows entry stamp lookup
  address gradeOf identity_preserved unique_permutation)

theorem group_append {A : Type} (g : A → Grade) (k : Grade) (xs ys : List A) :
    group g k (xs ++ ys) = group g k xs ++ group g k ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,group,ih]
    split <;> rfl

theorem emit_group (k : Grade) (b : Block) (i n : Nat) :
    group Row.grade k (b.emit i n) = if b.grade = k then b.emit i n else [] := by
  induction n generalizing i with
  | zero => rw [Block.emit];split <;> rfl
  | succ n ih =>
    rw [Block.emit,group,ih]
    change (if b.grade = k then _ else _) = _
    split <;> rfl

theorem group_expand (k : Grade) (xs : List Block) :
    group Row.grade k (expand xs) = expand (group Block.grade k xs) := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    rw [expand,group_append,ih,Block.rows,emit_group,group]
    split <;> rfl

theorem expand_append (xs ys : List Block) :
    expand (xs ++ ys) = expand xs ++ expand ys := by
  induction xs with
  | nil => rfl
  | cons b bs ih => rw [List.cons_append,expand,expand,ih,List.append_assoc]

theorem grouped (xs : List Block) :
    buckets Row.grade (expand xs) = expand (buckets Block.grade xs) := by
  unfold buckets
  rw [expand_append,expand_append,group_expand,group_expand,group_expand]

theorem all_join {A : Type} (f : A → Bool) (xs ys : List A)
    (left : xs.all f = true) (right : ys.all f = true) : (xs++ys).all f = true := by
  induction xs with
  | nil => exact right
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at left
    rw [List.cons_append,List.all_cons,Bool.and_eq_true]
    exact ⟨left.1,ih left.2⟩

theorem valid_group (k : Grade) {bs : List Block} {compact}
    (ok : bs.all (Block.ok compact) = true) :
    (group Block.grade k bs).all (Block.ok compact) = true := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    rw [group]
    split
    · rw [List.all_cons,Bool.and_eq_true]
      exact ⟨ok.1,ih ok.2⟩
    · exact ih ok.2

theorem valid_sorted {bs : List Block} {compact}
    (ok : bs.all (Block.ok compact) = true) :
    (buckets Block.grade bs).all (Block.ok compact) = true :=
  all_join _ _ _ (valid_group .four ok)
    (all_join _ _ _ (valid_group .three ok) (valid_group .two ok))

theorem dense_sort (bs : List Block) :
    let xs := expand bs
    let ys := sortedRows Row.grade xs
    ArraySort.Ordered (gradeOf Row.grade xs) ((stamp 0 xs).map address) (ys.map address) ∧
      ys.map Prod.snd = expand (buckets Block.grade bs) ∧
      ∀ p ∈ ys, ArraySort.Ratings.lookup xs p.1 = some p.2 :=
  ⟨ranked _ _,(stable_payload _ _).trans (grouped bs),fun _ hit => identity_preserved hit⟩
end JsProof.Test262.ArrayRatings
