import Test262IntlTemporalLimit

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
set_option maxHeartbeats 3200000
namespace JsProof.Test262.IntlTemporalLimit.Tests
open Objects
open Intl.TemporalLimit
open Intl.Options (ascii)
open IntlTemporalEra (Form)

def measured (raw : String) : Bool :=
  match lexAll raw with
  | .ok ts => match operand .dateTime false true ts with
    | some [] => true
    | _ => false
  | .error _ => false

def construct (n : String) :=
  "new Temporal.PlainDateTime(-271821,4,19,0,0,0,0,0," ++ n ++ ",calendar)"
example : measured (construct "1") = true := by kernel_rfl
example : measured (construct "0") = false := by kernel_rfl
example : measured (construct "1" ++ ".x") = false := by kernel_rfl

def sample (m : Form) : Program := ⟨m,(wanted m).map (required m)⟩
example : Passed (sample ⟨true,false⟩) := verified (by kernel_rfl)
example : Passed (sample ⟨false,true⟩) := verified (by kernel_rfl)
example : verify ⟨⟨true,true⟩,(sample ⟨true,false⟩).observed⟩ = false := by kernel_rfl
example : verify ⟨⟨false,true⟩,.equals ⟨ascii "year",none⟩ (-271821) none::
    (sample ⟨false,true⟩).observed.tail⟩ = false := by kernel_rfl

example : adjusted ⟨.date,false,.year⟩ = 271822 := rfl
example : numeral ⟨.date,false,.month⟩ = ascii "4" := by kernel_rfl
example : displayed .iso ⟨.date,false,.month⟩ = ascii "04" := by kernel_rfl
example : NumericText.Converts (ascii "04") (.ofInt 4) :=
  (NumericText.toNumber_iff ..).mp (by kernel_rfl)
example : find (request true false (ascii "year")) [⟨ascii "year",ascii "271822",.shared⟩] =
    none := by kernel_rfl
example : compatible .yearMonth .iso .gregorian = false := by kernel_rfl
example : compatible .date .iso .gregorian = true := by kernel_rfl
example : Dates.Epoch.clip (ms .date true) = .invalid := by kernel_rfl
example : Dates.Epoch.clip (ms .yearMonth true) = .finite (ms .yearMonth true) := by kernel_rfl
example : (civil .yearMonth false).yearMonth = true := precise.2.2.2.2
example : (civil .yearMonth false).date = false := precise.2.2.2.1
example : (civil .dateTime false).dateTime {} = false := precise.2.2.1
example : Temporal.validInstant (ns .date false) = false := lower.noon
end JsProof.Test262.IntlTemporalLimit.Tests

#print axioms JsProof.Test262.IntlTemporalLimit.passBoth
#print axioms JsProof.Test262.IntlTemporalLimit.verified
#print axioms JsProof.Test262.IntlTemporalLimit.iteration
#print axioms JsProof.Test262.IntlTemporalLimit.lower
#print axioms JsProof.Test262.IntlTemporalLimit.performed
#print axioms JsProof.Test262.IntlTemporalLimit.make
#print axioms JsProof.Test262.IntlTemporalLimit.combined
#print axioms JsProof.Objects.Intl.TemporalLimit.retained
#print axioms JsProof.Objects.Intl.TemporalLimit.middle
#print axioms JsProof.Objects.Intl.TemporalLimit.inString
#print axioms JsProof.Objects.Intl.TemporalLimit.shared
#print axioms JsProof.Objects.Intl.TemporalLimit.scan
#print axioms JsProof.Objects.Intl.TemporalLimit.looked
#print axioms JsProof.Objects.Intl.TemporalLimit.accepted
#print axioms JsProof.Objects.Intl.TemporalLimit.partial_requires
#print axioms JsProof.Objects.Intl.TemporalLimit.unclipped
#print axioms JsProof.Objects.Intl.TemporalLimit.precise
#print axioms JsProof.Objects.Intl.TemporalLimit.chronological
#print axioms JsProof.Objects.Intl.TemporalLimit.weekdays
