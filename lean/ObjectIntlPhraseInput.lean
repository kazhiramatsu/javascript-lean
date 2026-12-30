import ObjectIntlRelativeArray
import Test262Decimal
import Test262Reflexivity

/-!
A finite decimal-literal language for the English and Polish date-field
patterns. Unary minus includes zero. Number formatting rounds binary64
to at most three fractional places, with nearest ties away from zero.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Phrase
open Values (Number Text)
open Test262.Decimal

inductive Sample where
  | thousand | ten | two | one | zero | minusZero | minusOne | minusTwo | minusTen
  | minusThousand | fraction
  deriving Repr, Lean.ToExpr, DecidableEq

def Sample.negative : Sample → Bool
  | .minusZero | .minusOne | .minusTwo | .minusTen | .minusThousand => true
  | _ => false

def Sample.whole : Sample → Nat
  | .thousand | .minusThousand => 1000
  | .ten | .minusTen => 10
  | .two | .minusTwo => 2
  | .one | .minusOne => 1
  | .zero | .minusZero => 0
  | .fraction => 123456

def Sample.cents (q : Sample) :=
  if q = .fraction then 78 else 0

def Sample.numerator (q : Sample) := q.whole * 100 + q.cents

def Sample.number (q : Sample) :=
  Number.fromMagnitude q.negative (rank (q.numerator * scale) 100)

theorem Sample.binary64 (q : Sample) :
    Rounded q.negative q.numerator 100 q.number :=
  (ofRatio_iff ..).mp rfl

/-- The operation is defined on finite binary64 values. Rounding the
absolute value to thousandths precedes dropping final zeros. -/
def millesimal (n : Number) : Option (Bool × Nat) := do
  let (sign,u) ← n.finiteUnits
  return (sign,(u * 1000 + scale/2) / scale)

set_option exponentiation.threshold 4096 in
theorem Sample.fixed (q : Sample) :
    millesimal q.number = some (q.negative,q.numerator * 10) := by
  cases q <;> kernel_rfl

theorem Sample.finite (q : Sample) : q.number.isFinite = true := by
  cases q <;> kernel_rfl

theorem normalized (q : Sample) {word : Text} (ok : Relative.singular word = some word)
    (proto : ObjectId) (h : Heap S) :
    Relative.finish proto h q.number word = (.normal ⟨q.number,word⟩,h) := by
  rw [Relative.finish,q.finite,ok]; rfl

end JsProof.Objects.Intl.Phrase
