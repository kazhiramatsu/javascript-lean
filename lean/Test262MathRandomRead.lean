import Test262MathRandomLoop
import Test262MathNaNLex

/-!
Each admitted source contains the actual Math.random call, both assertion methods, the exact short-circuit test, and the dead throw. The positive bound makes the expected type string observable.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.MathRandom
open JsProof.Values
open Compound.ArithmeticNumber (sum)

open MathNaN.Read (take assertion)

abbrev Tokens := MathNaN.Tokens
def lex := MathNaN.lex

def parse (ts : Tokens) : Option Program := do
  let ⟨.less,_⟩::⟨.raw (.number count),_⟩::t ←
    take [.word "for",.lp,.word "var",.word "i",.eq,.number 0,.semi,.word "i"] ts | none
  let t ← MathNaN.Read.advance "i" (← take [.semi] t)
  let t ← take [.word "var",.word "val",.eq,.word "Math",.dot,.word "random",.lp,.rp,.semi] t
  let ⟨.raw (.str expected),_⟩::⟨.raw .comma,_⟩::⟨.raw (.str introText),_⟩::t ←
    take (assertion ++ [.word "typeof",.word "val",.comma]) t | none
  let ⟨.raw (.str message),_⟩::t ←
    take [.plus,.word "val",.rp,.semi,.word "assert",.dot,.word "notSameValue",.lp,
      .word "val",.comma,.word "NaN",.comma] t | none
  let ⟨.less,_⟩::⟨.raw (.number 0),_⟩::⟨.either,_⟩::⟨.raw (.word "val"),_⟩::
      ⟨.greaterEqual,_⟩::t ← take [.rp,.semi,.word "if",.lp,.word "val"] t | none
  let ⟨.raw (.word "new"),false⟩::t ← take [.number 1,.rp,.lc,.word "throw"] t | none
  let ⟨.raw (.str diagnostic),_⟩::t ← take [.word "Test262Error",.lp] t | none
  let [] ← take [.plus,.word "val",.rp,.semi,.rc,.rc] t | none
  return ⟨count,expected,introText,message,diagnostic⟩

def approved (p : Program) :=
  decide (0 < p.bound ∧ p.bound ≤ 2^53) && Text.equal p.expected (tag "number")

structure Runs (p : Program) : Prop where
  positive : 0 < p.bound
  bounded : p.bound ≤ 2^53
  universal : ∀ stream, Ranged stream → ∀ f,
    Walk p f stream 0 none (history p f stream 0 p.bound) (some (stream (p.bound-1)))

theorem Runs.expected (h : Runs p) : p.expected = tag "number" := by
  have sample := h.universal _ ranged_zero (fun _ => [])
  have pos := h.positive
  generalize p.bound = count at pos sample
  cases count with
  | zero => cases pos
  | succ n =>
    rw [history] at sample
    cases sample with
    | step _ body => exact (body_iff.mp body).2.1

theorem approved_iff : approved p = true ↔ Runs p := by
  rw [approved,Bool.and_eq_true,decide_eq_true_eq,Text.equal_iff]
  constructor
  · rintro ⟨⟨pos,bounded⟩,expected⟩
    refine ⟨pos,bounded,?_⟩
    intro stream ranged f
    have run := walk p bounded expected f ranged none (Nat.zero_add p.bound)
    have eq : last stream p.bound none p.bound = some (stream (p.bound-1)) := by
      cases h : p.bound with
      | zero => rw [h] at pos; cases pos
      | succ => rfl
    rw [eq] at run
    exact run
  · exact fun h => ⟨⟨h.positive,h.bounded⟩,h.expected⟩

end JsProof.Test262.MathRandom
