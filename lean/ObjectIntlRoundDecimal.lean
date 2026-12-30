import TextValue

/-!
ECMA-402 §16.5.16, decimal StringIntlMV. Keep the unrounded rational
and the sign of zero. The checker admits only short ordinary fixed-point
strings whose nonzero values stay in the normal finite binary64 range.
No binary64 nearest value is used in the decimal rounding step.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Round
open Values (Text)
set_option exponentiation.threshold 4096

structure Decimal where
  negative : Bool
  coefficient : Nat
  places : Nat
  deriving Repr, Lean.ToExpr, DecidableEq

def Decimal.denominator (x : Decimal) := 10 ^ x.places
def decimal (n : Nat) : Text := (Nat.toDigits 10 n).map Char.toNat
def fromUnits (xs : Text) := xs.foldl (fun a d => a * 10 + (d - 48)) 0

def sign : Text → Bool × Text
  | 45::t => (true,t)
  | t => (false,t)

def digit (n : Nat) := decide (48 ≤ n ∧ n ≤ 57)
def valid (xs : Text) := !xs.isEmpty && xs.all digit
def integral (text : Text) := text.takeWhile (fun n => decide (n ≠ 46))
def fractional (text : Text) := text.dropWhile (fun n => decide (n ≠ 46))

def parseParts (negative : Bool) (a b : Text) : Option Decimal :=
  let n := fromUnits (a ++ b)
  if (valid a && b.all digit) && (decide (b.length ≤ 80) && decide (n ≤ 10^80))
  then some ⟨negative,n,b.length⟩ else none

def parse (s : Text) : Option Decimal :=
  let (negative,p) := sign s
  match fractional p with
  | [] => parseParts negative (integral p) []
  | 46::d::t => parseParts negative (integral p) (d::t)
  | _ => none

def point : Text → Text
  | [] => []
  | d::xs => 46::d::xs

def signed : Bool → Text → Text
  | true,t => 45::t
  | false,t => t

def DigitsOf (xs : Text) := ∀ d ∈ xs, 48 ≤ d ∧ d ≤ 57

structure Exact (s : Text) (x : Decimal) : Prop where
  decoded : ∃ a b : Text, a ≠ [] ∧ DigitsOf a ∧ DigitsOf b ∧
    s = signed x.negative (a ++ point b) ∧ x.coefficient = fromUnits (a ++ b) ∧ x.places = b.length
  bounded : x.denominator ≤ 10^80 ∧ x.coefficient ≤ 10^80
  normal : x.coefficient ≠ 0 → x.denominator ≤ x.coefficient * 2^1022 ∧
    x.coefficient ≤ x.denominator * 2^1023

theorem digitsOf {xs} (all : List.all xs digit = true) : DigitsOf xs := by
  induction xs with
  | nil => exact fun _ no => nomatch no
  | cons d ds ih =>
    rw [List.all_cons,Bool.and_eq_true] at all
    intro k member
    cases member with
    | head => exact of_decide_eq_true all.1
    | tail _ rest => exact ih all.2 _ rest

theorem parts {s x neg a b}
    (code : s = signed neg (a ++ point b)) (ok : parseParts neg a b = some x) :
    Exact s x := by
  unfold parseParts at ok
  dsimp only at ok
  split at ok
  case isFalse => contradiction
  case isTrue h =>
    injection ok with eq
    subst x
    rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
    obtain ⟨h,w,u⟩ := h
    rw [valid,Bool.and_eq_true] at h
    have bound : 10 ^ b.length ≤ 10^80 := Nat.pow_le_pow_right (by decide) w
    refine ⟨⟨a,b,?_,digitsOf h.1.2,?_,code,rfl,rfl⟩,⟨bound,u⟩,?_⟩
    · exact fun bad => by rw [bad] at h; cases h.1.1
    · exact digitsOf h.2
    · intro ne
      exact ⟨Nat.le_trans (Nat.le_trans bound (by decide : 10^80 ≤ 2^1022))
          (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ne)),
        Nat.le_trans (Nat.le_trans u (by decide : 10^80 ≤ 2^1023))
          (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 10)))⟩

theorem parsed {s x} (ok : parse s = some x) : Exact s x := by
  have code : s = signed (sign s).1 (integral (sign s).2 ++ fractional (sign s).2) := by
    have whole : integral (sign s).2 ++ fractional (sign s).2 = (sign s).2 :=
      List.takeWhile_append_dropWhile ..
    rw [whole]
    unfold sign
    split <;> rfl
  unfold parse at ok
  dsimp only at ok
  split at ok
  next h =>
    rw [h] at code
    exact parts (b:=[]) code ok
  next d tail h =>
    rw [h] at code
    exact parts (b:=d::tail) code ok
  next => contradiction

end JsProof.Objects.Intl.Round
