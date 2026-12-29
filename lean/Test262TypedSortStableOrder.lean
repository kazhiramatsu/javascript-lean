import Test262TypedSortStableComparator
import Test262TypedSortStableReverse

/-!
For each four-entry bucket, descending input puts equal keys in
descending index value order. Stable sorting moves whole buckets,
leaving every tie in its original relative position. This equation
avoids a quadratic computation in the kernel replay of the script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortStable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open SourceArray (ascending descending)
open TypedArrays.NatSort (sort)

def group (n : Nat) := [4*n+3,4*n+2,4*n+1,4*n]
def blocks : Nat → List Nat
  | 0 => []
  | n+1 => blocks n ++ group n

private theorem within (n : Nat) {k : Nat} (small : k < 4) :
    grade (4*n+k) = Int.ofNat n := by
  change Int.ofNat ((4*n+k)/4) = Int.ofNat n
  rw [Nat.add_comm,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt small,Nat.zero_add]

private theorem last {x : Nat} {xs : List Nat}
    (prior : ∀ y ∈ xs, grade y < grade x) (tail : List Nat) :
    TypedArrays.NatSort.insert grade x (xs ++ tail) = xs ++ TypedArrays.NatSort.insert grade x tail := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [List.cons_append,TypedArrays.NatSort.insert,ite_eq_right (Int.not_le.mpr (prior y (.head _))),
      ih (fun z h => prior z (.tail _ h)),List.cons_append]

private theorem ties {n} {x y} (hx : x < 4) (hy : y < 4) (xs : List Nat) :
    TypedArrays.NatSort.insert grade (4*n+x) ((4*n+y)::xs) = (4*n+x)::(4*n+y)::xs := by
  have ok : grade (4*n+x) ≤ grade (4*n+y) := by
    rw [within n hx,within n hy];exact Int.le_refl _
  rw [TypedArrays.NatSort.insert,ite_eq_left ok]

private theorem after {n} (k : Nat) (hk : k < 4)
    (prior : ∀ x ∈ blocks n, x < 4*n) (tail : List Nat) :
    TypedArrays.NatSort.insert grade (4*n+k) (blocks n ++ tail) = blocks n ++ TypedArrays.NatSort.insert grade (4*n+k) tail := by
  apply last
  intro y h
  rw [within n hk]
  apply Int.ofNat_lt.mpr
  exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).mpr ((Nat.mul_comm 4 n) ▸ prior y h)

theorem reversed (n : Nat) : sort grade (descending (4*n)) = blocks n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have prior : ∀ x ∈ blocks n, x < 4*n := by
      rw [← ih]
      intro x h
      exact SourceArray.below ((TypedArrays.NatSort.perm grade _).mem_iff.mp h)
    rw [Nat.mul_succ]
    change TypedArrays.NatSort.insert grade (4*n+3) (TypedArrays.NatSort.insert grade (4*n+2) (TypedArrays.NatSort.insert grade (4*n+1)
      (TypedArrays.NatSort.insert grade (4*n+0) (sort grade (descending (4*n)))))) = _
    have bottom : TypedArrays.NatSort.insert grade (4*n+0) (blocks n) = blocks n ++ [4*n+0] := by
      have eq := after 0 (by decide) prior []
      rw [List.append_nil] at eq
      exact eq
    rw [ih,bottom,after 1 (by decide) prior,ties (n:=n) (x:=1) (y:=0) (by decide) (by decide),
      after 2 (by decide) prior,ties (n:=n) (x:=2) (y:=1) (by decide) (by decide),
      after 3 (by decide) prior,ties (n:=n) (x:=3) (y:=2) (by decide) (by decide)]
    rfl

private theorem append_ordered (xs : List Nat) (y : Nat)
    (before : ∀ x ∈ xs, x < y) :
    sort grade (xs ++ [y]) = sort grade xs ++ [y] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,sort,sort,ih (fun _ h => before _ (.tail _ h))]
    have le : grade x ≤ grade y := Int.ofNat_le.mpr (Nat.div_le_div_right (Nat.le_of_lt (before _ (.head _))))
    clear ih before
    generalize sort grade xs = ys
    induction ys with
    | nil => rw [List.nil_append,TypedArrays.NatSort.insert,TypedArrays.NatSort.insert,ite_eq_left le];rfl
    | cons z zs ih =>
      rw [List.cons_append,TypedArrays.NatSort.insert,TypedArrays.NatSort.insert]
      by_cases h : grade x ≤ grade z
      · rw [ite_eq_left h,ite_eq_left h];rfl
      · rw [ite_eq_right h,ite_eq_right h,ih];rfl

theorem ordered_input (n : Nat) : sort grade (ascending n) = ascending n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have prior : ∀ x ∈ (descending n).reverse, x < n :=
      fun x h => SourceArray.below (List.mem_reverse.mp h)
    rw [ascending,descending,List.reverse_cons,append_ordered _ _ prior]
    rw [ascending] at ih
    rw [ih]
end JsProof.Test262.TypedSortStable
