import Test262IntlDurationMixedRead
import Test262CompoundNumbers
import ObjectMathIntegral
import ObjectIteratorProposalNumbers
import Test262Reflexivity

/-!
Counterexample to converting each component to seconds in binary64
and summing rounded partials. Keep the BigInt divisions exact until
the explicit Number conversions. Number(Number(x)) is the identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationMixed
open Values Objects


open JsProof.Test262.Compound.ArithmeticNumber (product sum quotient remainder)
open Iteration.Proposal (integer integral)
open NumberOps (Exact isSafeInteger)
set_option exponentiation.threshold 4096

def Program.x (p : Program) := Number.ofNat p.ms
def Program.y (p : Program) := Number.ofNat p.us

def Program.naive (p : Program) : Option Number := do
  let a ← quotient p.x (.ofNat 1000)
  let b ← quotient p.y (.ofNat 1000000)
  return MathIntegral.eval .trunc (← sum a b)

def Program.pieces (p : Program) : Option Number := do
  let a ← integer (.number p.x)
  let b ← integer (.number p.y)
  sum (.ofInt (a.tdiv 1000)) (.ofInt (b.tdiv 1000000))

def Program.fraction (p : Program) : Option Number := do
  let a ← remainder p.x (.ofNat 1000)
  let scaled ← product a (.ofNat 1000)
  let b ← remainder p.y (.ofNat 1000000)
  return MathIntegral.eval .trunc (← quotient (← sum scaled b) (.ofNat 1000000))

def Program.refined (p : Program) : Option Number := do
  sum (← p.pieces) (← p.fraction)

def large := Number.ofNat 9007199254740992
def small := Number.ofNat 9007199254740991
def zero := Number.ofNat 0
def ms : Int := 4503599627370497024
def us : Int := 4503599627370494951424

theorem expanded : Exact (.number fixture.x) ms ∧ Exact (.number fixture.y) us := by
  constructor <;> unfold Exact <;> kernel_rfl

theorem truncated : fixture.naive = some large := by kernel_rfl

theorem rounded : fixture.pieces = some small := by kernel_rfl

theorem residual : fixture.fraction = some zero := by kernel_rfl

theorem adjusted : fixture.refined = some small := by
  rw [Program.refined,rounded,residual]
  kernel_rfl

theorem error : isSafeInteger (.number large) = false := by kernel_rfl
theorem safe : isSafeInteger (.number small) = true := by kernel_rfl

end JsProof.Test262.IntlDurationMixed
