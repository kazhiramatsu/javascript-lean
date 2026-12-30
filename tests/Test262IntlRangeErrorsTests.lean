import Test262Reflexivity
import Test262IntlRangeErrors

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlRangeErrors.Checks
open Objects Values



open Objects.Intl.Endpoints
def noneHere := Term.literal (.number .nan)
def n (v : Nat) := Term.literal (.number (.ofNat v))
def bad : Term := .literal (.number .posInfinity)

example : evaluate .date undef (.poison true) = some .typeError := by kernel_rfl
example : evaluate .date (.poison false) undef = some .typeError := by kernel_rfl
example : evaluate .date bad (.poison false) = some .marker := by kernel_rfl
example : evaluate .dateParts (.poison true) bad = some .marker := by kernel_rfl
example : evaluate .dateParts noneHere .date = some .rangeError := by kernel_rfl
example : evaluate .date .date bad = some .rangeError := by kernel_rfl
example : evaluate .date .now .date = none := by kernel_rfl
example : evaluate .number noneHere (.symbol 7) = some .typeError := by kernel_rfl
example : evaluate .numberParts (n 7) noneHere = some .rangeError := by kernel_rfl
example : evaluate .plural noneHere (n 4) = some .rangeError := by kernel_rfl
example : evaluate .plural (n 4) (n 4) = none := by kernel_rfl
example : magnitude IntlLocaleRange.codec .negZero = some .negativeZero := by kernel_rfl
example : primitive .number IntlLocaleRange.codec (.primitive (.text [51])) = none := by kernel_rfl
example : Setup.date.receiver = 23 := by kernel_rfl
example : Scene.dateSlot ≠ Setup.now.receiver := by decide

def admits (s : String) := Id.run do
  let .ok tokens := lexAll s | return false
  let some p := parse tokens | return false
  return verify p

def plural (body : String) := "const pr = new Intl.PluralRules();" ++ body
def dated (body : String) := "var dtf = new Intl.DateTimeFormat();" ++ body

example : admits (plural "assert.throws(TypeError,()=>{pr.selectRange(NaN,Symbol(8));});") = true :=
  by kernel_rfl
example : admits (plural "assert.throws(RangeError,()=>{pr.selectRange(NaN,Symbol(8));});") = false :=
  by kernel_rfl
example : admits (plural "assert.throws(TypeError,()/*\n*/=>{pr.selectRange()});") = false :=
  by kernel_rfl
example : admits (dated "assert.throws(TypeError,()=>{dtf.formatRangeToParts(poison);});") = false :=
  by kernel_rfl
example : admits (dated "var poison={valueOf(){throw/*\r*/new Test262Error();}};") = false :=
  by kernel_rfl
example : admits (dated "var poison={valueOf(){throw new Test262Error();}};assert.throws(Test262Error,()=>{dtf.formatRangeToParts(NaN,poison);});") = true :=
  by kernel_rfl
example : admits (dated "var poison={valueOf(){throw new Test262Error();}};assert.throws(TypeError,()=>{dtf.formatRangeToParts(undefined,poison);});") = true :=
  by kernel_rfl

example (clock : Scene.Clock) (h : Scene.Store) (live : Scene.Stable h) :
    TrialSteps .date clock 0 h bad (.poison true) .marker ∧
      ¬ TrialSteps .date clock 0 h bad (.poison true) .rangeError := by
  have first : TrialSteps .date clock 0 h bad (.poison true) .marker :=
    checked clock 0 live (by kernel_rfl)
  exact ⟨first,excludes first (by decide)⟩

#print axioms JsProof.Test262.IntlRangeErrors.passBoth
#print axioms JsProof.Objects.Intl.Endpoints.steps_iff
#print axioms JsProof.Objects.Intl.Endpoints.right_precedes
#print axioms JsProof.Test262.IntlRangeErrors.Scene.unwrapped
#print axioms JsProof.Test262.IntlRangeErrors.excludes
end JsProof.Test262.IntlRangeErrors.Checks
