import Test262MathRoundLoop
import Test262MathNaNLex

/-!
The parser keeps the exceptional literal and loop limit from the complete source. Both bounds must agree in magnitude, the divisor and offset are checked as actual Numbers, and the decrement must stay on its identifier's line.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathRound
open JsProof.Values
open Compound.ArithmeticNumber (sum quotient)
open MathIntegral (eval Rounded)
open MathDual (Small tenth)

open MathNaN.Read (take scalar assertion Words)

abbrev Tokens := MathNaN.Tokens
def lex := MathNaN.lex

structure Program where
  bound : Nat
  special : Number
  deriving Repr, Lean.ToExpr

def division (ts : Tokens) : Option Tokens := do
  let ⟨.divide,_⟩::t ← take [.word "x",.eq,.word "i"] ts | none
  let (den,t) ← scalar t
  guard (den = Number.ofInt 10)
  take [.semi] t

def assertionEnd (ts : Tokens) : Option Tokens := do
  let t ← take (assertion ++ [.word "Math",.dot,.word "round",.lp,.word "x",.rp,.comma,
      .word "Math",.dot,.word "floor",.lp,.word "x",.plus]) ts
  let (offset,t) ← scalar t
  guard (offset = halfNumber)
  let ⟨.raw (.str _),_⟩::t ← take [.rp,.comma] t | none
  take [.rp,.semi,.rc] t

def parse (ts : Tokens) : Option Program := do
  let ⟨.lessEqual,_⟩::⟨.raw (.number bound),_⟩::t ←
    take [.word "for",.lp,.word "var",.word "i",.eq,.number 0,.semi,.word "i"] ts | none
  let t ← MathNaN.Read.advance "i" (← take [.semi] t)
  let t ← assertionEnd (← division (← take [.word "var"] t))
  let ⟨.greaterEqual,_⟩::t ←
    take [.word "for",.lp,.word "i",.eq,.minus,.number 5,.semi,.word "i"] t | none
  let ⟨.decrement,false⟩::t ← take [.minus,.number bound,.semi,.word "i"] t | none
  let t ← take [.rp,.lc,.word "if",.lp,.word "i",.same,.minus,.number 5,
    .rp,.lc,.word "x",.eq] t
  let (special,t) ← scalar t
  let t ← division (← take [.semi,.rc,.word "else",.lc] t)
  let [] ← assertionEnd (← take [.rc] t) | none
  return ⟨bound,special⟩

def approved (p : Program) : Bool := decide (5 ≤ p.bound ∧ p.bound ≤ 1000) && valid p.special

structure Runs (p : Program) : Prop where
  lower : 5 ≤ p.bound
  upper : p.bound ≤ 1000
  increasing : Walk false p.bound p.special 0 none (p.bound+1) (some (argument p.special false p.bound))
  decreasing : Walk true p.bound p.special 5 (some (argument p.special false p.bound))
    (p.bound-5+1) (some (argument p.special true p.bound))
  each : ∀ s n, n ≤ p.bound → (s = true → 5 ≤ n) → Iteration s n p.special

theorem approved_iff : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true,decide_eq_true_eq,valid_iff]
  constructor
  · rintro ⟨⟨lo,hi⟩,first⟩
    have reached : 5 + (p.bound-5+1) = p.bound + 1 := by
      rw [← Nat.add_assoc,Nat.add_sub_of_le lo]
    refine ⟨lo,hi,?_,?_,fun _ _ le start => iteration (Nat.le_trans le hi) start first⟩
    · exact walk (s:=false) none hi (by intro bad; cases bad) (Nat.zero_add (p.bound+1)) first
    · exact walk (s:=true) _ hi (fun _ => Nat.le_refl 5) reached first
  · exact fun run => ⟨⟨run.lower,run.upper⟩,run.decreasing.initial⟩

end JsProof.Test262.MathRound
