import Test262IntlTemporalEraDifference

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.IntlTemporalEraDifference.Tests
open Objects.Intl.TemporalEra
open IntlTemporalEra
open Objects.Intl.Options (ascii)

def sample (pair parts : Bool) : IntlTemporalEra.Program :=
  let m := Form.mk pair parts
  ⟨m,kinds.map (expected m)⟩

example : verifyFor true (sample true false) = false := by kernel_rfl
example : verifyFor false (sample false true) = false := by kernel_rfl
example : verifyFor true (sample true true) = true := by kernel_rfl
example : FirstFailure (sample true false) := firstFailure (by kernel_rfl)

example : Shape (.plain .date) [narrowEra []] := ⟨[],.head _⟩
example : answer [narrowEra []] = true := by kernel_rfl
example : ¬ starts (ascii "A") (ascii "11") := by
  intro h
  have no := (firstFailure (p:=sample false false) (by kernel_rfl)).checked
  rw [starts,no] at h
  cases h
end JsProof.Test262.IntlTemporalEraDifference.Tests

#print axioms JsProof.Test262.IntlTemporalEraDifference.flags
#print axioms JsProof.Test262.IntlTemporalEraDifference.projected
#print axioms JsProof.Test262.IntlTemporalEraDifference.era_not_date
#print axioms JsProof.Test262.IntlTemporalEraDifference.incompatible
#print axioms JsProof.Test262.IntlTemporalEraDifference.firstFailure
#print axioms JsProof.Test262.IntlTemporalEraDifference.passFor
