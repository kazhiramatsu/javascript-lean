import Test262IntlPluralTextGrid
import Test262BigIntRadix

/-!
ECMA-262 6.1.6.1.20. At these magnitudes any shortest representation must be an exact integer in bases 2, 8 and 16. The argument uses a competing spelling of the input itself. No preferred implementation choice among possible shortest significands is assumed.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPluralText
open Values


open BigIntRadix (Valid Digits magnitude)

inductive Base where
  | binary | octal | hex
  deriving DecidableEq, Repr, Lean.ToExpr

def Base.radix : Base → Nat
  | .binary => 2
  | .octal => 8
  | .hex => 16

def Base.width : Base → Nat
  | .binary => 20
  | .octal => 7
  | .hex => 5

theorem Base.bounds (b : Base) : Valid b.radix ∧ 2^20 ≤ b.radix^b.width ∧ b.radix^b.width ≤ cap := by
  unfold Valid
  cases b <;> decide

def ratio (r s : Nat) : Int → Nat × Nat
  | .ofNat j => (s * r^j,1)
  | .negSucc j => (s,r^(j+1))

structure Spells (n r s k : Nat) (power : Int) : Prop where
  lo : r^k ≤ s
  hi : s < r^(k+1)
  rounds : rankOf (ratio r s power).1 (ratio r s power).2 = rankOf n 1

def Minimal (n r k : Nat) := ∀ s j e, Spells n r s j e → k ≤ j

variable {n r s j k : Nat} {e : Int} {b : Base}

theorem competitor (pos : 0 < n) (bound : n < r^j) :
    ∃ k, k+1 ≤ j ∧ Spells n r n k 0 := by
  induction j with
  | zero => exact False.elim (Nat.not_lt_of_ge pos bound)
  | succ j ih =>
    rcases Nat.lt_or_ge n (r^j) with lt|ge
    · obtain ⟨k,small,value⟩ := ih lt
      exact ⟨k,Nat.le.step small,value⟩
    · refine ⟨j,Nat.le_refl _,ge,bound,?_⟩
      change rankOf (n * r^0) 1 = rankOf n 1
      rw [Nat.pow_zero,Nat.mul_one]

theorem exact_radix (narrow : n < 2^20) (ok : Isolated n)
    (valid : Spells n b.radix s k e) (minimal : Minimal n b.radix k) : ∃ d : Nat, e = .ofNat d ∧ s * b.radix^d = n := by
  have positive := Nat.lt_of_lt_of_le (by decide : 0 < 2) b.bounds.1.1
  obtain ⟨j,fits,one⟩ := competitor ok.valid (Nat.lt_of_lt_of_le narrow b.bounds.2.1)
  have size := Nat.le_trans (Nat.succ_le_succ (minimal _ _ _ one)) fits
  have small := Nat.lt_of_lt_of_le valid.hi (Nat.le_trans (Nat.pow_le_pow_right positive size) b.bounds.2.2)
  cases e with
  | ofNat d =>
    have same := isolated (x:=s*b.radix^d) ok Nat.zero_lt_one (.inl rfl) valid.rounds
    rw [Nat.mul_one] at same
    exact ⟨d,rfl,same⟩
  | negSucc d =>
    have same := isolated (d:=b.radix^(d+1)) ok (Nat.pow_pos positive) (.inr small) valid.rounds
    have low : n*b.radix ≤ s := by
      rw [same]
      have one : b.radix^1 ≤ b.radix^(d+1) :=
        Nat.pow_le_pow_right positive (Nat.succ_le_succ (Nat.zero_le _))
      rw [Nat.pow_one] at one
      exact Nat.mul_le_mul_left n one
    have upper := Nat.lt_of_le_of_lt low valid.hi
    rw [Nat.pow_succ b.radix k] at upper
    have proper : n < b.radix^k := Nat.lt_of_not_ge fun opp =>
      Nat.not_le_of_lt upper (Nat.mul_le_mul_right b.radix opp)
    obtain ⟨z,fewer,exactN⟩ := competitor ok.valid proper
    exact False.elim ((Nat.not_le_of_lt fewer) (minimal _ _ _ exactN))

def UniqueRadix (b : Base) (n : Nat) :=
  Digits b.radix n (magnitude b.radix n) ∧
    (n = 0 ∨ (∀ s k e, Spells n b.radix s k e → Minimal n b.radix k →
      ∃ d : Nat, e = .ofNat d ∧ s * b.radix^d = n)) ∧
    ∀ digits, Digits b.radix n digits → digits = magnitude b.radix n

theorem unique (narrow : n < 2^20) (ok : guardBand n = true) (b : Base) :
    UniqueRadix b n := by
  have done := BigIntRadix.complete b.bounds.1 n
  refine ⟨done,?_,fun _ alt => alt.unique done⟩
  by_cases zero : n = 0
  · exact .inl zero
  · exact .inr (fun _ _ _ => exact_radix narrow (guarded ok (Nat.pos_of_ne_zero zero)))

end JsProof.Test262.IntlPluralText
