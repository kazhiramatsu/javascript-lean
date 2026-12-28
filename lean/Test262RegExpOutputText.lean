import Test262RegExpOutputPrior
import Test262RegExpOutputCells

/-! Compare actual UTF-16 sequences. The write replacing the initial
boolean must supply the true value observed by the last assertion. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpOutput
open Objects
open Values (Text)
open RegExpSweep (Names)
open RegExpFault (Input)

structure Comparison where
  same : Bool
  expected : Text
  deriving Lean.ToExpr

def Comparison.holds (c : Comparison) (v : Text) :=
  if c.same then v = c.expected else v ≠ c.expected

def Comparison.check (c : Comparison) (v : Text) :=
  if c.same then decide (v = c.expected) else decide (v ≠ c.expected)

theorem comparison_iff : Comparison.check c v = true ↔ c.holds v := by
  rw [Comparison.check,Comparison.holds]
  split <;> exact decide_eq_true_iff

structure Conversion where
  names : Names
  subject : Text
  source : Input
  seed : Bool
  test : Comparison
  deriving Lean.ToExpr

def Conversion.run (c : Conversion) : Option Bool := do
  if fresh c.names then
    let (x,h) ← build none c.source
    let (i,u) ← result x h (some c.subject)
    let (v,_) ← render u i
    return c.test.check v
  else none

def Conversion.Correct (c : Conversion) :=
  ∃ x h i u v t, Built none c.source x h ∧ Cells c.names c.subject x.id c.seed true ∧
    Invoked x h (some c.subject) (.normal (some i),u) ∧ Stringified u i v t ∧ c.test.holds v

theorem conversion (ok : Conversion.run c = some true) : c.Correct := by
  dsimp only [Conversion.run] at ok
  split at ok
  next valid =>
    obtain ⟨⟨x,h⟩,made,rest⟩ := Assign.bind_some_iff.mp ok
    obtain ⟨⟨i,u⟩,hit,more⟩ := Assign.bind_some_iff.mp rest
    obtain ⟨⟨v,t⟩,value,last⟩ := Assign.bind_some_iff.mp more
    exact ⟨x,h,i,u,v,t,built made,stored valid _ _ _ _,returned hit,rendered value,
      comparison_iff.mp (Option.some.inj last)⟩
  next => cases ok

end JsProof.Test262.RegExpOutput
