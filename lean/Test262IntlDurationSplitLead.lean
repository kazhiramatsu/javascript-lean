import ObjectIntlDurationPeel
import ObjectIntlDurationPrevious
import Test262IntlDurationTimeArithmetic

/-!
Construct the largest leading component from an exact BigInt bound.
Adjust only when converting the quotient to binary64 and back rounded
it upwards. The one-word decrement is justified by the two typed views
over a common private buffer, for either allowed byte order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationSplit
open Values Objects


open Intl.Duration
open Iteration.Proposal (integer integral)
open IntlDurationTime (Period periods Prefix maxSafe)
set_option exponentiation.threshold 4096

def limit := ceiling - 1

theorem established :
    integer (.number (Number.ofNat maxSafe)) = some (Int.ofNat maxSafe) ∧
    (Int.ofNat maxSafe * 1000000000 + 999999999 : Int) = Int.ofNat limit :=
  ⟨by kernel_rfl,by kernel_rfl⟩

def raw (k : Period) := limit / k.axis.scale
def candidate (k : Period) := Number.ofNat (raw k)

def lead (k : Period) : Nat :=
  match k.sub with
  | none => raw k
  | some p => p.threshold - p.ulp

inductive Chose (k : Period) : Prop where
  | below :
      integer (.number (candidate k)) = some (Int.ofNat (lead k)) →
      lead k ≤ raw k → Chose k
  | above (n : Nat) :
      integer (.number (candidate k)) = some (Int.ofNat n) →
      raw k < n →
      (∀ little h, ∃ mid t, Previous.Run (candidate k) little h mid t) →
      integer (.number (Previous.down (candidate k))) = some (Int.ofNat (lead k)) →
      Chose k

theorem chosen (k : Period) : Chose k := by
  cases k with
  | days | hours | minutes | seconds =>
    exact .below (by kernel_rfl) (Nat.le_refl _)
  | milliseconds =>
    exact .above Prefix.milli.threshold (by kernel_rfl) (by decide)
      (fun little h => Previous.performed (by kernel_rfl) little h) (by kernel_rfl)
  | microseconds =>
    exact .above Prefix.micro.threshold (by kernel_rfl) (by decide)
      (fun little h => Previous.performed (by kernel_rfl) little h) (by kernel_rfl)
  | nanoseconds =>
    exact .above Prefix.nano.threshold (by kernel_rfl) (by decide)
      (fun little h => Previous.performed (by kernel_rfl) little h) (by kernel_rfl)

def initial (k : Period) : Intl.Duration.State :=
  ⟨limit-lead k*k.axis.scale,blank.set k.axis (lead k)⟩

theorem positive (k : Period) : 0 < k.axis.scale := by cases k <;> decide

theorem exactValue (k : Period) : Accurate (lead k) := by
  unfold Accurate
  cases k <;> kernel_rfl

theorem available (k : Period) : lead k*k.axis.scale ≤ limit := by cases k <;> decide
theorem remainder (k : Period) : (initial k).remaining < 2^53 := by cases k <;> decide

structure Started (k : Period) : Prop where
  nonzero : 0 < k.axis.scale
  quotient : (Int.ofNat limit).tdiv k.axis.scale = Int.ofNat (raw k)
  adjusted : Chose k
  first : NumberOps.Exact (.number (.ofNat (lead k))) (Int.ofNat (lead k))
  conserved : lead k*k.axis.scale + (initial k).remaining = limit
  ready : (initial k).Live

theorem start (k : Period) : Started k :=
  ⟨positive k,rfl,chosen k,(exactValue k).exact,Nat.add_sub_of_le (available k),
    blank_ok.set _ (exactValue k),remainder k⟩

end JsProof.Test262.IntlDurationSplit
