import Test262Reflexivity
import Test262IntlTestOptions

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlTestOptions.Checks
open Objects Values
open Intl.Options (ascii)

open Intl.TestOptions

def data : Data := ⟨false,some false,.h24,true,false,true⟩

example : project data .numeric .none = some (ArrayCallback.boolean false) := rfl
example : project {data with kn := none} .numeric (some true) = none := rfl
example : project data (.hour12 true) (some true) = some (ArrayCallback.boolean true) := rfl
example : project data (.hour12 true) none = some (ArrayCallback.boolean false) := rfl
example : project {data with matchedHour:=false} (.hour12 false) (some true) = none := rfl
example : ¬ agrees .punctuation .missing (project {data with punctuation := true} .punctuation none) := by
  rw [punctuationFallback]; intro h; cases h
example : ¬ agreesText (.field .zone) none (some (ascii "longGeneric")) := by
  rw [zoneRestriction]; exact fun h => by cases h <;> contradiction
example : Projected (.field .zone) (.some (ascii "long")) (some (ascii "longGeneric")) :=
  .matched (s:="longGeneric") (by decide)
example : checks (.field .zone) ⟨.text (ascii "shortOffset"),.failure⟩ = false := by kernel_rfl
example : checks .caseFirst ⟨.method (ascii "upper"),.success (ascii "lower")⟩ = false := by kernel_rfl
example : verify [.flag .numeric,.text .caseFirst] = true := by kernel_rfl
example : run (.text (.field .zone)) = true := by kernel_rfl
example : run (.text (.field .month)) = true := by kernel_rfl
example : run (.text (.field .second)) = true := by kernel_rfl
example : run (.text (.field .weekday)) = true := by kernel_rfl
example : components.foldl (fun n c => n + count (.text (.field c))) 0 = 77 := rfl
example : verify [] = false := by kernel_rfl

def reads (src : String) : Option Program := Id.run do
  let .ok ts := lexAll src | return none
  return parse ts

example : reads "testOption(Intl.Collator,'ignorePunctuation','boolean',undefined,false);" =
    some [.flag .punctuation] := by kernel_rfl
example : reads "testOption(Intl.Collator,'ignorePunctuation','boolean',undefined,true);" =
    none := by kernel_rfl
example : reads "testOption(Intl.Collator,'ignorePunctuation','boolean',undefined,false); foo();" =
    none := by kernel_rfl

#print axioms JsProof.Objects.Intl.TestOptions.punctuationFallback
#print axioms JsProof.Objects.Intl.TestOptions.zoneRestriction
#print axioms JsProof.Objects.Intl.TestOptions.consistent
#print axioms JsProof.Test262.IntlTestOptions.passBoth
end JsProof.Test262.IntlTestOptions.Checks
