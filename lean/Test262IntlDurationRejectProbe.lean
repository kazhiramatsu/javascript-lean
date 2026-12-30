import Test262IntlDurationRejectRead
import Test262JSONDecimal
import Test262Reflexivity

/-!
The two forEach checks exercise every unit. A fractional input is represented exactly by its binary64 payload. The other is negative infinity. Observe all and only the Gets up to the offending key.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationReject
open Values Objects


set_option exponentiation.threshold 4096
open Intl.Duration (Axis Input evaluate Report Reason Fails fails_sound order fails)
open Iteration.Proposal (integer integral)
open Intl.Options (ascii)
def Probe.value : Probe → Number
  | .fraction => .ofBits 0x4004000000000000
  | .infinity => .negInfinity

theorem exactFraction : JSONDecimal.Converts ⟨false,25,-1⟩ Probe.fraction.value ∧
    NumberOps.Ratio (.number Probe.fraction.value) 5 2 :=
  ⟨JSONDecimal.convert_iff.mp (by kernel_rfl),by decide,Int.ofNat (5*2^1073),by kernel_rfl,by kernel_rfl⟩

theorem notInteger (p : Probe) (z : Int) : ¬ NumberOps.Exact (.number p.value) z := by
  intro eq
  have failed : integer (.number p.value) = none := by cases p <;> rfl
  rw [integral.mpr eq] at failed
  cases failed

def Probe.fields (p : Probe) (k : Axis) : Intl.Digits.Access.Entries := [(k.name,.primitive (.number p.value))]
def Probe.input (p : Probe) (k : Axis) := Input.bag (p.fields k)
def trace (k : Axis) := order.takeWhile (fun u => decide (u ≠ k)) ++ [k]
def report (k : Axis) : Report := ⟨trace k,.error (.nonIntegral k)⟩

theorem precise (p : Probe) (k : Axis) : evaluate (p.fields k) = some (report k) := by
  cases p <;> cases k <;> rfl

theorem checked (p : Probe) (k : Axis) : fails (p.input k) .rangeError = true := by
  have eq : Intl.Duration.analyze (p.input k) = some (report k) := precise p k
  rw [fails,Intl.Duration.resolve,eq];rfl
end JsProof.Test262.IntlDurationReject
