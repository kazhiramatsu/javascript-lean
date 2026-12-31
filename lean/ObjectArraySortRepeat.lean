import ObjectArraySortDecorate

/-!
Reapplying a stable sort with the same partial key function is a fixed point.
The undecorated payloads may have duplicates. Fresh indices follow their
current order, independently of the old indices.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.ArraySort
def reindex (i : Nat) (xs : List Entry) : List Entry :=
  match xs with
  | [] => []
  | x::xs => {x with index:=i} :: reindex (i+1) xs

theorem redecorated {key : Keyer} {xs : List Entry}
    (valid : ∀ x ∈ xs, key x.value = some x.key) (i : Nat) :
    decorate key i (xs.map Entry.value) = some (reindex i xs) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,decorate,valid _ (.head _),ih (fun y h => valid y (.tail _ h))]
    rfl

theorem reindexed_key {xs : List Entry} {i : Nat} {x : Entry} (hit : x ∈ reindex i xs) :
    i ≤ x.index ∧ ∃ y ∈ xs, y.key = x.key := by
  induction xs generalizing i with
  | nil => cases hit
  | cons y ys ih =>
    rw [reindex] at hit
    rcases List.mem_cons.mp hit with rfl | h
    · exact ⟨Nat.le_refl _,y,.head _,rfl⟩
    · obtain ⟨le,z,hz,eq⟩ := ih h
      exact ⟨Nat.le_of_succ_le le,z,.tail _ hz,eq⟩

theorem reindexed_order {xs : List Entry} (ok : xs.Pairwise Before) (i : Nat) :
    (reindex i xs).Pairwise Before := by
  induction xs generalizing i with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ok
    refine .cons ?_ (ih tail _)
    intro y hy
    obtain ⟨later,z,hz,e⟩ := reindexed_key hy
    exact ⟨e ▸ (head _ hz).1,fun _ => later⟩

theorem Ordered.idempotent {key : Keyer} {xs ys} (first : Ordered key xs ys) :
    Ordered key ys ys := by
  obtain ⟨es,rs,h,⟨perm,ok⟩,rfl⟩ := first
  have valid : ∀ x ∈ rs, key x.value = some x.key :=
    fun x e => ((decorated h).2.2 _ (perm.mem_iff.mp e)).2
  have new := redecorated valid 0
  exact ⟨_,_,new,⟨.refl _,reindexed_order ok 0⟩,(decorated new).1⟩

theorem Ordered.fixed {key : Keyer} {xs ys zs} (first : Ordered key xs ys)
    (again : Ordered key ys zs) : zs = ys := again.unique first.idempotent


end JsProof.Objects.ArraySort
