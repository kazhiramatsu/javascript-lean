import Test262StringReplaceMathPuff
import Test262CompoundNumbers
import Test262Reflexivity

/-! The loop counts differ by one from the shift exponent for a
two-unit seed. Keep both counts explicit in the certificate. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.StringReplaceMath
open Objects
open Values (Text Number Datum)
open StringScripts (World)
open Strings.Build (copies copies_length copies_valid)
open Objects.Compound.Power (Engine ExactAt Inputs)

open JsProof.Test262.Compound.ArithmeticNumber (run)

def shift (n : Nat) := run (.ofNat 1) (.ofNat n) .shl

theorem shifted : shift 20 = some (.ofNat 1048576) ∧
    shift 16 = some (.ofNat 65536) := by
  constructor <;> kernel_rfl

def subject := copies [49] (2^20)
def template := copies [36,49] (2^15)

theorem one_valid : Text.Valid [49] := Text.valid_singleton.mpr (by decide)
theorem two_valid : Text.Valid [36,49] :=
  show Text.Valid ([36] ++ [49]) from Text.valid_append.mpr
    ⟨Text.valid_singleton.mpr (by decide),one_valid⟩

theorem subject_ready : Puffed [49] 1048576 20 subject :=
  puff one_valid (by decide) (by decide) rfl rfl

theorem template_ready : Puffed [36,49] 65536 15 template :=
  puff two_valid (by decide) (by decide) rfl rfl

end JsProof.Test262.StringReplaceMath
