import ObjectCompoundPower
import Test262IteratorProposalNoCoerce

/-! Number::exponentiate step 13 is implementation-approximated.
The draft-method diagnostic is conditional on two exact observations.
Subtraction by one is ordinary binary64 arithmetic in the model. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorProposalExponent
open Objects
open Objects.Compound.Power (Inputs Engine ExactAt)
open Values (Number)

structure Powers where
  low : Number
  high : Number

def values (e : Engine) : Powers :=
  ⟨e (.ofNat 2) (.ofNat 32),e (.ofNat 2) (.ofNat 53)⟩

def target : Powers := ⟨.ofNat (2^32),.ofNat (2^53)⟩

def Exact (e : Engine) := ExactAt e 2 32 ∧ ExactAt e 2 53

theorem measured (e : Engine) : values e = target ↔ Exact e := by
  constructor
  · intro eq; exact ⟨congrArg Powers.low eq,congrArg Powers.high eq⟩
  · rintro ⟨lo,hi⟩
    unfold ExactAt at lo hi
    rw [values,lo,hi]
    rfl

theorem inputs : Inputs 2 32 ∧ Inputs 2 53 :=
  ⟨⟨Number.natural_exact (by decide),Number.natural_exact (by decide),
    Number.natural_exact (by decide)⟩,⟨Number.natural_exact (by decide),
    Number.natural_exact (by decide),Number.natural_exact (by decide)⟩⟩

inductive Size where
  | literal (negative : Bool) (n : Nat)
  | low | high | predecessor
  deriving Repr, Lean.ToExpr

def Size.eval (p : Powers) : Size → Option Number
  | .literal false n => some (.ofNat n)
  | .literal true n => some (Number.ofNat n).negate
  | .low => some p.low
  | .high => some p.high
  | .predecessor => Compound.ArithmeticNumber.sum p.low (.ofInt (-1))

theorem predecessor : Size.eval target .predecessor = some (.ofNat 4294967295) := by decide +kernel

theorem negative_zero : Size.eval target (.literal true 0) = some Number.negZero := by decide +kernel

end JsProof.Test262.IteratorProposalExponent
