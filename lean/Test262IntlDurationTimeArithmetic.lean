import Test262IntlDurationTimeSyntax
import Test262IntlDurationPowerState
import ObjectMathIntegral
import ObjectIntlDurationPrevious
import Test262CompoundNumbers
import Test262Reflexivity

/-!
Round once at each Number operation. Integral operands, literal
conversion and nextDown inputs are retained separately. In each of
these three binades the predecessor distance is one binary64 ulp.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationTime
open Values Objects


set_option exponentiation.threshold 4096
open JsProof.Test262.Compound.ArithmeticNumber (product sum quotient)
open Intl.Duration
open IntlDurationPower (Case Right)

def maxSafe := 9007199254740991
def start (good : Bool) : Option Number :=
  if good then some (.ofNat maxSafe) else sum (.ofNat maxSafe) (.ofNat 1)

def Prefix.threshold (p : Prefix) := (maxSafe + 1) * p.factor
def Prefix.ulp : Prefix → Nat
  | .milli => 1024
  | .micro => 1048576
  | .nano => 1073741824

def Formula.compute (good : Bool) : Formula → Option Number
  | .coarse n => do
    let q ← quotient (← start good) (.ofNat n)
    return MathIntegral.eval (if good then .floor else .ceil) q
  | .seconds => start good
  | .multiply p => do product (← start good) (.ofNat p.factor)
  | .literal p => do
    let x := Number.ofNat p.threshold
    if good then
      guard (Previous.supports x)
      return Previous.down x
    return x

def Formula.nat (good : Bool) : Formula → Nat
  | .coarse n => maxSafe / n + (if good then 0 else 1)
  | .seconds => maxSafe + (if good then 0 else 1)
  | .multiply p | .literal p => p.threshold - (if good then p.ulp else 0)

def Formula.sample (g : Bool) (k : Period) (f : Formula) : Case :=
  ⟨k.axis,.ofNat (f.nat g),Int.ofNat (f.nat g),g⟩

theorem active (p : Prefix) (little : Bool) (initial : DataViews.Bytes) :
    ∃ mid final, Previous.Run (.ofNat p.threshold) little initial mid final := by
  apply Previous.performed
  cases p <;> kernel_rfl

theorem start_exact (g : Bool) : start g = some (.ofNat (maxSafe + (if g then 0 else 1))) := by
  cases g <;> kernel_rfl

theorem literal (g : Bool) (p : Prefix) :
    Formula.compute g (.literal p) = some (.ofNat (Formula.nat g (.literal p))) := by
  cases p <;> cases g <;> kernel_rfl

theorem multiplied (g : Bool) (p : Prefix) :
    Formula.compute g (.multiply p) = some (.ofNat (Formula.nat g (.multiply p))) := by
  rw [Formula.compute,start_exact]
  cases p <;> cases g <;> kernel_rfl

end JsProof.Test262.IntlDurationTime
