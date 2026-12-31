import Test262IntlNumberLimits

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlNumberLimits.Tests

open Objects.Intl.NumberLimits

def read (s : String) (rad : Spelling) : Option Nat := do
  let .ok ts := lexAll ("var " ++ name rad .below ++ "=" ++ s ++ ";") | none
  let (n,[]) ← binding rad .below ts | none
  return n

example : read "\"31\"" .decimal = some 31 := by kernel_rfl
example : read "\"0x1f\"" .hex = some 31 := by kernel_rfl
example : read "\"0b11111\"" .binary = some 31 := by kernel_rfl
example : read "\"0o37\"" .octal = some 31 := by kernel_rfl
example : read "31" .decimal = none := by kernel_rfl
example : read "\"0x1f\"" .decimal = none := by kernel_rfl
example : read "\"0b21\"" .binary = none := by kernel_rfl
example : read "\"0x\"" .hex = none := by kernel_rfl
example : read "\"0o38\"" .octal = none := by kernel_rfl
example : read "\"0b1 1\"" .binary = none := by kernel_rfl
example : read "\"0xf" .hex = none := by kernel_rfl

def sample : Program := ⟨limits,limits,limits,limits⟩

example : verify {sample with octal := ⟨midpoint,midpoint⟩} = false := by kernel_rfl
example : Passed sample := verified (by kernel_rfl)
example {d} (sep : Distinct d) : Observed sample d (forMagnitude exactEdge) :=
  ((verified (p:=sample) (by kernel_rfl)).diagnostic _ sep).exactPass

example {d} (sep : Distinct d) (choice : Nat → Bool)
    (same : choice midpoint = choice (midpoint-1)) :
    ¬Observed sample d (forMagnitude choice) := by
  intro all
  obtain ⟨high,low⟩ := (((verified (p:=sample) (by kernel_rfl)).diagnostic _ sep).fixed _).mp all
  exact Bool.noConfusion (high.symm.trans (same.trans low))

example {d} (sep : Distinct d) (pick : Decisions)
    (binary : pick .binary .below = true) :
    ¬Observed sample d pick := by
  intro ok
  have choice := (((verified (p:=sample) (by kernel_rfl)).diagnostic _ sep).calls pick).mp ok
  exact Bool.noConfusion (binary.symm.trans (choice .binary .below))

end JsProof.Test262.IntlNumberLimits.Tests

#print axioms JsProof.Objects.Intl.NumberLimits.cutoff
#print axioms JsProof.Objects.Intl.NumberLimits.wide
#print axioms JsProof.Objects.Intl.NumberLimits.same_leading
#print axioms JsProof.Objects.Intl.NumberLimits.same_options
#print axioms JsProof.Objects.Intl.NumberLimits.brackets
#print axioms JsProof.Objects.Intl.NumberLimits.nearest
#print axioms JsProof.Objects.Intl.NumberLimits.only
#print axioms JsProof.Objects.Intl.NumberLimits.converted
#print axioms JsProof.Objects.Intl.NumberLimits.Converted.unique
#print axioms JsProof.Objects.Intl.NumberLimits.direct
#print axioms JsProof.Objects.Intl.NumberLimits.actual
#print axioms JsProof.Objects.Intl.NumberLimits.holds_iff
#print axioms JsProof.Objects.Intl.NumberLimits.complete_iff
#print axioms JsProof.Objects.Intl.NumberLimits.consistent_iff
#print axioms JsProof.Objects.Intl.NumberLimits.matchesExact
#print axioms JsProof.Objects.Intl.NumberLimits.lowFails
#print axioms JsProof.Objects.Intl.NumberLimits.highFails
#print axioms JsProof.Test262.IntlNumberLimits.digit_lt
#print axioms JsProof.Test262.IntlNumberLimits.digits
#print axioms JsProof.Test262.IntlNumberLimits.numeral
#print axioms JsProof.Test262.IntlNumberLimits.quoted
#print axioms JsProof.Test262.IntlNumberLimits.scanned
#print axioms JsProof.Test262.IntlNumberLimits.readToEnd
#print axioms JsProof.Test262.IntlNumberLimits.radixBound
#print axioms JsProof.Test262.IntlNumberLimits.recover
#print axioms JsProof.Test262.IntlNumberLimits.decoded
#print axioms JsProof.Test262.IntlNumberLimits.translates
#print axioms JsProof.Test262.IntlNumberLimits.bigPass
#print axioms JsProof.Test262.IntlNumberLimits.line_iff
#print axioms JsProof.Test262.IntlNumberLimits.observed_iff
#print axioms JsProof.Test262.IntlNumberLimits.conditional
#print axioms JsProof.Test262.IntlNumberLimits.verified
#print axioms JsProof.Test262.IntlNumberLimits.passBoth
