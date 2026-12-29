import Test262UriRejectCatch
import Test262Reflexivity

/-!
Certificate for decimalToPercentHexString from decimalToHexString.js on byte inputs. No hexadecimal conversion or signed shift is delegated to the engine.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.UriReject
open JsProof.Values
open UriCodec (Mode escape Malformed)

def table : Text := [48,49,50,51,52,53,54,55,56,57,65,66,67,68,69,70]

/-- A mask with four low one bits retains exactly these positions. -/
def lowFour (n : Nat) : Nat :=
  n%2 + ((n >>> 1)%2)*2 + ((n >>> 2)%2)*4 + ((n >>> 3)%2)*8

/-- Helper expression using the two bitwise indices and its actual table.
These indices are nonnegative after the byte's ToInt32 conversion. -/
def helper (n : Nat) : Option Text := do
  let u := (DynamicUnary.int32 (.ofNat n)).toNat
  let high ← Text.unitAt table (lowFour (u >>> 4))
  let low ← Text.unitAt table (lowFour u)
  return [37,high,low]

def checkByte (n : Nat) : Bool :=
  decide (DynamicUnary.int32 (.ofNat n) = .ofNat n ∧ helper n = some (escape n)) &&
  Objects.Strings.allowed (escape n)

theorem byte_cases : NumericSpaces.checks checkByte 0 256 = true := by kernel_rfl

theorem format (small : n < 256) :
    DynamicUnary.int32 (.ofNat n) = .ofNat n ∧ helper n = some (escape n) ∧ Text.Valid (escape n) := by
  have ok := (NumericSpaces.checks_iff _ _ _).mp byte_cases n (Nat.zero_le _) small
  rw [checkByte,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1,ok.1.2,(Objects.Strings.allowed_iff.mp ok.2).1⟩

def rejected (m : Mode) (s : Text) : Bool :=
  Objects.Strings.allowed s && decide (UriCodec.decode m s = some .uriError)

theorem rejection (ok : rejected m s = true) : Reject m s := by
  rw [rejected,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨convert (Objects.Strings.allowed_iff.mp ok.1),UriCodec.decode_iff.mp ok.2⟩

end JsProof.Test262.UriReject
