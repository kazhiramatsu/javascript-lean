import ObjectStringSeries

/-! A fixed-length nonempty query on a consecutive run has a closed
form indexOf result. Jumping beyond its unique start excludes every
later occurrence, even when more than one unit remains. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Objects.Strings.Series
open Values (Text Number Datum)

variable {a n k w j : Nat}

theorem found (a : Nat) (pos : 0 < w) (fits : k+w ≤ n) (lo : j ≤ k) :
    Occurrence.first (units a n) (units (a+k) w) j = some k := by
  have allowed : j ≤ (units a n).length := by
    rw [length]
    exact Nat.le_trans lo (Nat.le_trans (Nat.le_add_right ..) fits)
  refine (Occurrence.first_iff allowed).mpr ⟨lo,(occurrence pos fits).mpr rfl,?_⟩
  exact fun i _ early hit => Nat.ne_of_lt early ((occurrence pos fits).mp hit)

theorem absent (a : Nat) (pos : 0 < w) (fits : k+w ≤ n) (late : k < j) (within : j ≤ n) :
    Occurrence.first (units a n) (units (a+k) w) j = none := by
  have allowed : j ≤ (units a n).length := by rw [length];exact within
  apply (Occurrence.first_none allowed).mpr
  intro i lo hit
  rw [(occurrence pos fits).mp hit] at lo
  exact Nat.not_le_of_lt late lo

inductive Origin where
  | zero | current | next
  deriving Lean.ToExpr, DecidableEq

def Origin.offset (k : Nat) : Origin → Nat
  | .zero => 0
  | .current => k
  | .next => k+1

def Origin.misses : Origin → Bool
  | .next => true
  | _ => false

def answer (k : Nat) (miss : Bool) := Search.index (if miss then none else some k)

theorem bounded (start : Origin) (pos : 0 < w) (fits : k+w ≤ n) : start.offset k ≤ n := by
  have yes : k+1 ≤ n := Nat.le_trans (Nat.add_le_add_left pos k) fits
  cases start with
  | zero => exact Nat.zero_le n
  | current => exact Nat.le_of_succ_le yes
  | next => exact yes

theorem position (a : Nat) (jle : j ≤ n) (small : n ≤ 65536) :
    Search.clamp (units a n) (.ofNat j) = j := by
  rw [Search.clamp,length,ArraySearch.trunc_nat (exact_bound (Nat.le_trans jle small)),
    ArrayEdit.clamp,Nat.min_eq_right jle]

theorem search_result (a : Nat) (pos : 0 < w) (fits : k+w ≤ n) (small : n ≤ 65536) (start : Origin) :
    Search.answer (units a n) (units (a+k) w) (Number.ofNat (start.offset k)) .indexOf =
      answer k start.misses := by
  rw [Search.answer,position a (bounded start pos fits) small]
  cases start with
  | zero => rw [Origin.offset,found a pos fits (Nat.zero_le k)];rfl
  | current => rw [Origin.offset,found a pos fits (Nat.le_refl k)];rfl
  | next =>
    have within : k+1 ≤ n := bounded .next pos fits
    rw [Origin.offset,absent a pos fits (Nat.lt_succ_self k) within]
    rfl

end JsProof.Objects.Strings.Series
