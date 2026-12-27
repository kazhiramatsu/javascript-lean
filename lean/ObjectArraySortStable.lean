import ObjectArraySortOrder

/-! Stable sorting for already collected values. Each occurrence has a
distinct original index, even if two values are equal. The specification
uses permutation, order and stability. It does not prescribe a particular
sequence of comparator calls. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.ArraySort

structure Entry where
  key : SortKey
  index : Nat
  value : Value
  deriving Repr, DecidableEq

def Earlier (x y : Entry) := x.index < y.index

def Before (x y : Entry) :=
  le x.key y.key = true ∧ (x.key = y.key → Earlier x y)

def Stable (xs ys : List Entry) := ys.Perm xs ∧ ys.Pairwise Before

def insert (x : Entry) : List Entry → List Entry
  | [] => [x]
  | y :: ys => if le x.key y.key then x :: y :: ys else y :: insert x ys

def order : List Entry → List Entry
  | [] => []
  | x :: xs => insert x (order xs)

variable {x y z : Entry} {xs ys zs : List Entry}

theorem Before.asymm (a : Before x y) (b : Before y x) : False := by
  have eq := antisymm a.1 b.1
  exact Nat.lt_asymm (a.2 eq) (b.2 eq.symm)

theorem Before.transitive (a : Before x y) (b : Before y z) : Before x z := by
  refine ⟨trans a.1 b.1,?_⟩
  intro eq
  have reverse : le y.key x.key = true := eq.symm ▸ b.1
  have xy := antisymm a.1 reverse
  exact Nat.lt_trans (a.2 xy) (b.2 (xy.symm.trans eq))

theorem insert_perm (x : Entry) (xs : List Entry) : (insert x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    rw [insert]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

theorem order_perm (xs : List Entry) : (order xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (insert_perm x (order xs)).trans (.cons x ih)

theorem insert_before (prior : ∀ y ∈ xs, Earlier x y) (sorted : xs.Pairwise Before) :
    (insert x xs).Pairwise Before := by
  induction xs with
  | nil => exact .cons (fun _ h => nomatch h) .nil
  | cons y ys ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    rw [insert]
    split
    · next small =>
      refine List.pairwise_cons.mpr ⟨?_,sorted⟩
      have a : Before x y := ⟨small,fun _ => prior y (.head _)⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | tail
      · exact a
      · exact a.transitive (first z tail)
    · next later =>
      refine List.pairwise_cons.mpr ⟨?_,ih (fun z h => prior z (.tail _ h)) rest⟩
      intro z hz
      rcases List.mem_cons.mp ((insert_perm x ys).mem_iff.mp hz) with rfl | tail
      · have reverse := (total z.key y.key).resolve_left later
        exact ⟨reverse,fun eq => False.elim (later (eq ▸ reflexive y.key))⟩
      · exact first _ tail

theorem ordered (prior : xs.Pairwise Earlier) : Stable xs (order xs) := by
  refine ⟨order_perm _,?_⟩
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp prior
    exact insert_before (fun z h => first z ((order_perm xs).mem_iff.mp h)) (ih rest)

theorem pairwise_unique (same : xs.Perm ys) (left : xs.Pairwise Before)
    (right : ys.Pairwise Before) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact same.symm.eq_nil.symm
  | cons x xs ih =>
    cases ys with
    | nil => cases same.eq_nil
    | cons y ys =>
      obtain ⟨low,tail⟩ := List.pairwise_cons.mp left
      obtain ⟨first,rest⟩ := List.pairwise_cons.mp right
      rcases List.mem_cons.mp (same.mem_iff.mp (.head _)) with xy | belongs
      · subst y
        exact congrArg (List.cons x) (ih same.cons_inv tail rest)
      · rcases List.mem_cons.mp (same.mem_iff.mpr (.head _)) with yx | present
        · subst y
          exact congrArg (List.cons x) (ih same.cons_inv tail rest)
        · exact False.elim ((low y present).asymm (first x belongs))

theorem Stable.unique (a : Stable xs ys) (b : Stable xs zs) : ys = zs :=
  pairwise_unique (a.1.trans b.1.symm) a.2 b.2

theorem stable_iff (prior : xs.Pairwise Earlier) : order xs = ys ↔ Stable xs ys :=
  ⟨fun eq => eq ▸ ordered prior,fun ok => (ordered prior).unique ok⟩

end JsProof.Objects.ArraySort
