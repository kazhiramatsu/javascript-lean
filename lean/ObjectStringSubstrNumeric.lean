import ObjectStringSubstrPlan

/-! Reference arithmetic for Annex B.2.2.1. Integer arithmetic is exact
on the stated domain. The start may be negative zero. The count, end,
and final subtraction have positive sign when their value is zero.
The start sign does not affect either UTF-16 offset. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Objects.Strings.Substr.Reference
open Values (Number Text)
open ArraySearch (truncate)

def limit : Nat := 2^52

def bounded : Offset → Prop
  | .negative k => k+1 ≤ limit
  | .natural k => k ≤ limit
  | _ => True

def small : Offset → Bool
  | .negative k => decide (k+1 ≤ limit)
  | .natural k => decide (k ≤ limit)
  | _ => true

theorem small_iff : small x = true ↔ bounded x := by
  cases x <;> simp only [small,bounded,decide_eq_true_eq]

-- Number.isNaN ? 0 : Math.trunc. Keep the sign of a finite truncation
-- to zero until a mathematical index is required.
def integer (x : Number) : Offset × Bool :=
  if x.isNaN then (.natural 0,false) else
  match x.finiteUnits with
  | none => (if x = .negInfinity then .negInfinity else .posInfinity,false)
  | some (negative,units) =>
    let magnitude := units / 2^1074
    (.signed negative magnitude,negative && decide (magnitude = 0))

theorem integer_index (x : Number) : (integer x).1 = truncate x := by
  rw [integer]
  split
  next nan =>
    cases (Number.isNaN_iff _).mp nan
    rfl
  next good =>
    cases hit : x.finiteUnits with
    | some pair =>
      obtain ⟨neg,u⟩ := pair
      exact (ArraySearch.trunc_finite hit).symm
    | none =>
      cases x with
      | nan => exact False.elim (good rfl)
      | signed neg m =>
        rw [Number.finiteUnits] at hit
        split at hit
        next => cases hit
        next big =>
          have top : m.val = Values.Binary64.infinity := Nat.le_antisymm
            (Nat.le_of_lt_succ m.isLt) (Nat.le_of_not_gt big)
          have eq : m = ⟨Values.Binary64.infinity,Nat.lt_succ_self _⟩ := Fin.ext top
          subst m
          cases neg <;> rfl

theorem signed_zero : integer .negZero = (.natural 0,true) ∧
    integer .posZero = (.natural 0,false) ∧ integer .nan = (.natural 0,false) :=
  ⟨rfl,rfl,rfl⟩

def start (size : Nat) : Offset → Nat
  | .negInfinity => 0
  | .negative k => ((size : Int) - (↑(k+1) : Int)).toNat
  | .natural k => min k size
  | .posInfinity => size

def count (size : Nat) : Option Offset → Nat
  | none | some .posInfinity => size
  | some (.natural n) => min n size
  | _ => 0

def stop (size : Nat) (a : Offset) (b : Option Offset) :=
  min (start size a + count size b) size

theorem start_eq (size : Nat) (a : Offset) : start size a = first size a := by
  cases a with
  | negInfinity => exact (relative size 0).2.1.symm
  | negative k => exact (Int.toNat_sub ..).trans (relative size k).1.symm
  | natural k => exact Nat.min_comm _ _
  | posInfinity => exact (relative size 0).2.2.symm

theorem count_eq (size : Nat) (b : Option Offset) : count size b = amount size b := by
  cases b with
  | none => rfl
  | some k =>
    cases k with
    | natural => exact Nat.min_comm _ _
    | _ => rfl

theorem stop_eq (size : Nat) (a : Offset) (b : Option Offset) :
    stop size a b = (window size a b).last := by
  rw [stop,start_eq,count_eq]
  rfl

theorem bounds (size : Nat) (a : Offset) (b : Option Offset) :
    start size a ≤ size ∧ count size b ≤ size ∧
    start size a ≤ stop size a b ∧ stop size a b ≤ size := by
  rw [start_eq,count_eq,stop_eq]
  exact ⟨first_le ..,amount_le ..,forward ..,(valid ..).2⟩

def Exact (n : Nat) :=
  n ≤ 2^53 ∧ (Number.ofNat n).finiteUnits = some (false,n*2^1074)

theorem exact_small (n : Nat) (h : n ≤ limit) : Exact n := by
  have le := Nat.le_trans h (show limit ≤ 2^53 by decide)
  exact ⟨le,Number.natural_exact le⟩

theorem exact_add (x y : Nat) (a : x ≤ limit) (b : y ≤ limit) : Exact (x+y) := by
  have le : x+y ≤ 2^53 := Nat.add_le_add a b
  exact ⟨le,Number.natural_exact le⟩

theorem exact_negative {size n : Nat} (h : size ≤ limit) (k : n ≤ limit) :
    let z := (size : Int) - (n : Int)
    (Number.ofInt z).finiteUnits = some (decide (z < 0),z.natAbs*2^1074) := by
  apply Number.int_exact
  exact Nat.le_trans (Int.natAbs_sub_le ..) (Nat.add_le_add h k)

def signedStart (size : Nat) (x : Number) :=
  if (integer x).2 then Number.negZero else Number.ofNat (start size (integer x).1)

theorem negative_zero (size : Nat) (x : Number) (neg : (integer x).2 = true) :
    start size (integer x).1 = 0 := by
  unfold integer at *
  split at neg
  · cases neg
  · rename_i diff
    rw [ite_eq_right diff]
    cases eq : x.finiteUnits with
    | none => rw [eq] at neg;cases neg
    | some pair =>
      obtain ⟨sign,u⟩ := pair
      rw [eq] at neg
      obtain ⟨minus,zero⟩ := (Bool.and_eq_true ..).mp neg
      dsimp only
      rw [minus,of_decide_eq_true zero]
      exact Nat.min_eq_left (Nat.zero_le _)

theorem offset (size : Nat) (x : Number) (h : size ≤ limit) :
    truncate (signedStart size x) = .natural (start size (integer x).1) := by
  rw [signedStart]
  split
  next neg => rw [negative_zero _ _ neg];rfl
  next =>
    have le := Nat.le_trans (bounds size (integer x).1 none).1 h
    exact ArraySearch.trunc_nat (exact_small _ le).1

end JsProof.Objects.Strings.Substr.Reference
