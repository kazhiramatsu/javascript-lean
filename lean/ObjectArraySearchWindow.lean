import ObjectModel
import NumberPrecision

/-! Array search windows, ECMA-262 (2025) §§23.1.3.16–17 and 23.1.3.20.
The length is captured once. The window represents a visit order without
materializing the array, including near the 2^53-1 LengthOfArrayLike cap.
A missing offset remains distinct from an explicit undefined. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096

namespace JsProof.Objects.ArraySearch
open Values

inductive Method where
  | includes | indexOf | lastIndexOf
  deriving Repr, DecidableEq, Lean.ToExpr

-- Negative n denotes -(n+1), so truncation cannot create a negative zero.
inductive Offset where
  | negInfinity | negative (n : Nat) | natural (n : Nat) | posInfinity
  deriving Repr, DecidableEq, Lean.ToExpr

def Offset.signed : Bool → Nat → Offset
  | false,n => .natural n
  | true,0 => .natural 0
  | true,n+1 => .negative n

def truncate (x : Number) : Offset :=
  match x.finiteUnits with
  | some (negative,units) => .signed negative (units / 2^1074)
  | none => match x with
    | .nan => .natural 0
    | .signed true _ => .negInfinity
    | .signed false _ => .posInfinity

def limit : Nat := 9007199254740991

def toLength : Offset → Nat
  | .natural n => min n limit
  | .posInfinity => limit
  | _ => 0

theorem trunc_finite {x : Number} {negative : Bool} {units : Nat}
    (finite : x.finiteUnits = some (negative,units)) :
    truncate x = .signed negative (units / 2^1074) := by unfold truncate; rw [finite]

theorem trunc_nat {n : Nat} (small : n ≤ 2^53) :
    truncate (.ofNat n) = .natural n := by
  rw [trunc_finite (Number.natural_exact small),
    Nat.mul_div_cancel _ (show 0 < 2^1074 from Nat.pow_pos (by decide))]
  rfl

theorem trunc_negative {n : Nat} (small : n+1 ≤ 2^53) :
    truncate (.ofInt (.negSucc n)) = .negative n := by
  rw [trunc_finite (Number.int_exact (z := .negSucc n) small),
    Nat.mul_div_cancel _ (show 0 < 2^1074 from Nat.pow_pos (by decide))]
  rw [decide_eq_true (Int.negSucc_lt_zero n)]
  rfl

theorem trunc_special : truncate .nan = .natural 0 ∧ truncate .posZero = .natural 0 ∧
    truncate .negZero = .natural 0 ∧ truncate .posInfinity = .posInfinity ∧
    truncate .negInfinity = .negInfinity := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem length_bounded (x : Offset) : toLength x ≤ limit := by
  cases x with
  | natural => exact Nat.min_le_right _ _
  | posInfinity => exact Nat.le_refl _
  | _ => exact Nat.zero_le _

theorem length_nat {n : Nat} (small : n ≤ limit) :
    toLength (truncate (.ofNat n)) = n := by
  rw [trunc_nat (Nat.le_trans small (by decide)),toLength,Nat.min_eq_left small]

-- For descending traversal, skip is the number of high indices to drop.
structure Window where
  length : Nat
  skip : Nat
  descending : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

def Window.count (w : Window) := w.length - w.skip

def Window.index (w : Window) (position : Nat) :=
  if w.descending then w.count - (position+1) else w.skip + position

def forward (len : Nat) : Option Offset → Nat
  | none | some .negInfinity => 0
  | some .posInfinity => len
  | some (.natural n) => n
  | some (.negative n) => len - (n+1)

def backward (len : Nat) : Option Offset → Nat
  | none | some .posInfinity => 0
  | some .negInfinity => len
  | some (.natural n) => len - (n+1)
  | some (.negative n) => n

def window (method : Method) (len : Nat) (fromIndex : Option Offset) : Window :=
  match method with
  | .lastIndexOf => ⟨len,backward len fromIndex,true⟩
  | _ => ⟨len,forward len fromIndex,false⟩

theorem window_length (m : Method) (len : Nat) (fromIndex : Option Offset) :
    (window m len fromIndex).length = len := by cases m <;> rfl

variable {w : Window} {a b : Nat}

theorem Window.within (hit : a < w.count) : w.index a < w.length := by
  rw [Window.index]
  split
  · exact Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hit)
      (Nat.zero_lt_succ a)) (Nat.sub_le _ _)
  · rw [Nat.add_comm]
    exact Nat.lt_sub_iff_add_lt.mp hit

theorem Window.order (prior : a < b) (small : b < w.count) :
    if w.descending then w.index b < w.index a else w.index a < w.index b := by
  unfold Window.index
  cases w.descending with
  | true => exact Nat.sub_lt_sub_left (Nat.lt_of_le_of_lt prior small) (Nat.succ_lt_succ prior)
  | false => exact Nat.add_lt_add_left prior _

theorem Window.unique (prior : a < b) (small : b < w.count) : w.index a ≠ w.index b := by
  have order := Window.order prior small
  split at order
  · exact Ne.symm (Nat.ne_of_lt order)
  · exact Nat.ne_of_lt order

theorem from_end (len n : Nat) :
    (window .lastIndexOf len (some (.negative n))).count = len - n ∧
    (window .indexOf len (some (.negative n))).index 0 = len - (n+1) ∧
    (window .includes len (some (.negative n))).index 0 = len - (n+1) :=
  ⟨rfl,rfl,rfl⟩

theorem omitted (len : Nat) :
    (window .lastIndexOf len none).count = len ∧
    (window .indexOf len none).count = len ∧
    (window .includes len none).count = len := ⟨rfl,rfl,rfl⟩

theorem infinities (len : Nat) :
    (window .lastIndexOf len (some .negInfinity)).count = 0 ∧
    (window .indexOf len (some .posInfinity)).count = 0 ∧
    (window .includes len (some .posInfinity)).count = 0 ∧
    (window .lastIndexOf len (some .posInfinity)).count = len ∧
    (window .indexOf len (some .negInfinity)).count = len ∧
    (window .includes len (some .negInfinity)).count = len :=
  ⟨Nat.sub_self _,Nat.sub_self _,Nat.sub_self _,rfl,rfl,rfl⟩

end JsProof.Objects.ArraySearch
