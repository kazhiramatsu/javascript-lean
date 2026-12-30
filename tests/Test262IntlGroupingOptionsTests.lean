import Test262Reflexivity
import Test262IntlGroupingOptions

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlGroupingOptions.Checks
open Objects Values
open Intl.Options (ascii)
open Intl.GroupingOptions
open Intl.Grouping (result)

def token (s : String) := Input.string (ascii s)
example : check ⟨true,token "true",some (token "min2")⟩ = true := by kernel_rfl
example : check ⟨true,.flag true,some (token "min2")⟩ = false := by kernel_rfl
example : check ⟨false,token "false",some (.flag false)⟩ = false := by kernel_rfl
example : check ⟨false,.flag false,some (.flag false)⟩ = true := by kernel_rfl
example : check ⟨true,.null,some (.flag false)⟩ = true := by kernel_rfl
example : check ⟨false,.empty,none⟩ = true := by kernel_rfl
example : check ⟨true,.amount,none⟩ = true := by kernel_rfl
example : check ⟨true,token "min2",none⟩ = false := by kernel_rfl
example : check ⟨true,.omitted,some (token "auto")⟩ = false := by kernel_rfl
example : resolve true .undef = some .min2 := rfl
example : resolve false (token "AUTO") = none := by kernel_rfl
example : resolve true (token "") = some .never := by kernel_rfl
example : verify [] = false := by kernel_rfl
def readOne (s : String) : Option Query := do
  let .ok ts := lexAll s | none
  let (x,[]) ← Read.check true ts | none
  return x
example : readOne "assert.sameValue(render({notation:'compact',useGrouping:'false'}),'min2','ok');" =
    some ⟨true,token "false",some (token "min2")⟩ := by kernel_rfl
example : readOne "assert.sameValue(render({useGrouping:42,useGrouping:0}),false,'bad');" = none :=
  by kernel_rfl
example : readOne "assert.sameValue(render({useGrouping:true}),'always','ok'); f()" = none :=
  by kernel_rfl
#print axioms JsProof.Test262.IntlGroupingOptions.numeral
#print axioms JsProof.Objects.Intl.ResultField.visible
#print axioms JsProof.Test262.IntlGroupingOptions.passBoth
end JsProof.Test262.IntlGroupingOptions.Checks
