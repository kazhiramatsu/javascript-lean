import Test262Reflexivity
import Test262IntlTestString

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlTestString.Checks
open Objects Values
open Intl.Options (ascii)
open Intl.TestString

example : run (.locale .duration) = true := by kernel_rfl
example : run (.locale .collator) = true := by kernel_rfl
example : run (.locale .number) = true := by kernel_rfl
example : run (.locale .date) = true := by kernel_rfl
example : run .usage = true := by kernel_rfl
example : run .sensitivity = true := by kernel_rfl
example : run .formatMatcher = true := by kernel_rfl
example : run .priority = true := by kernel_rfl
example : run .style = true := by kernel_rfl
example : run (.currencyDisplay true) = true := by kernel_rfl
example : run (.currencyDisplay false) = true := by kernel_rfl

example : checks .usage ⟨.method (ascii "sort"),.success (ascii "search")⟩ = false := by kernel_rfl
example : checks .usage ⟨.text (ascii "SORT"),.failure⟩ = true := by kernel_rfl
example : checks .sensitivity ⟨.missing,.success (ascii "variant")⟩ = true := by kernel_rfl
example : checks .style ⟨.text (ascii "unit"),.success (ascii "unit")⟩ = false := by kernel_rfl
example : checks (.currencyDisplay true) ⟨.text (ascii "narrowSymbol"),.failure⟩ = false := by kernel_rfl
example : decideOption (.currencyDisplay false) (.text (ascii "narrowSymbol")) =
    .accepted (ascii "narrowSymbol") := by kernel_rfl
example : phases .style = [.extraKey,.construction,.comparison] := rfl
example : phases (.locale .number) = [.construction] := rfl
example : (fallback (.currencyDisplay false)).length = 0 := rfl
example : verify [] = false := by kernel_rfl

def rejectedReader (src : String) : Bool := Id.run do
  let .ok ts := lexAll src | return false
  return (parse ts).isNone

example : rejectedReader "testOption(Intl.NumberFormat,'style','string',['decimal'],'decimal');" =
    true := by kernel_rfl
example : rejectedReader "testOption(Intl.Collator,'usage','string',['sort','search'],'search');" =
    true := by kernel_rfl

#print axioms JsProof.Objects.Intl.TestString.selected
#print axioms JsProof.Test262.IntlTestString.passBoth
end JsProof.Test262.IntlTestString.Checks
