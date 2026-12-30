import Test262Reflexivity
import Test262IntlNumberUnit

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlNumberUnit.Checks
open Objects Values
open Intl.Options (ascii)
open Intl.NumberUnit

example : wellFormed (ascii "pound-per-second") = true := by kernel_rfl
example : wellFormed (ascii "fluid-ounce-per-mile-scandinavian") = true := by kernel_rfl
example : wellFormed (ascii "acre-per-per-foot") = false := by kernel_rfl
example : wellFormed (ascii "acre-per-minute-per-day") = false := by kernel_rfl
example : wellFormed (ascii "ACRE") = false := by kernel_rfl
example : wellFormed (ascii "milliampere") = false := by kernel_rfl
example : currency [305,110,114] = false := by kernel_rfl
example : Strings.Casing.transform .upper [305,110,114] = ascii "INR" := by kernel_rfl
example : currency [223,80] = false := by kernel_rfl
example : Strings.Casing.transform .upper [223,80] = ascii "SSP" := by kernel_rfl
example : checkCode true (ascii "uSd") = true := by kernel_rfl
example : run ⟨.money,none,some (ascii "invalid")⟩ = .noCurrency := by kernel_rfl
example : run ⟨.money,some (ascii "eur"),some (ascii "bad")⟩ = .malformedUnit := by kernel_rfl
example : run ⟨.measure,some (ascii "19"),none⟩ = .malformedCurrency := by kernel_rfl
example : run ⟨.measure,none,none⟩ = .noUnit := by kernel_rfl
example : run ⟨.omitted,some (ascii "XX"),none⟩ = .malformedCurrency := by kernel_rfl
example : moneySlot ⟨.decimal,some (ascii "EUR"),none⟩ = none := by kernel_rfl

def accepted (body : String) : Bool :=
  match lexAll body with
  | .ok ts => (parse ts).any verify
  | _ => false

example : accepted "const units=['day-per-','APRIL'];for(const unit of units){assert.throws(RangeError,()=>new Intl.NumberFormat(undefined,{style:'unit',unit}),`Throw for ${unit}`);}" = true := by kernel_rfl
example : accepted "const units=['week'];for(const unit of units){assert.throws(RangeError,()=>new Intl.NumberFormat(undefined,{style:'unit',unit}),`Throw for ${unit}`);}" = false := by kernel_rfl
example : accepted "const units=['bad'];for(const unit of units){assert.throws(RangeError,()\n=>new Intl.NumberFormat(undefined,{style:'unit',unit}),`Throw for ${unit}`);}" = false := by kernel_rfl

#print axioms JsProof.Test262.IntlNumberUnit.passBoth
#print axioms JsProof.Objects.Intl.NumberUnit.unique
#print axioms JsProof.Objects.Intl.NumberUnit.wellFormed_iff
#print axioms JsProof.Objects.Intl.NumberUnit.noLater
#print axioms JsProof.Objects.Intl.NumberUnit.earlier
end JsProof.Test262.IntlNumberUnit.Checks
