import Test262Reflexivity
import Test262IntlFirstDay

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlFirstDay.DeltaChecks
open Objects Values
open Intl.Options (ascii)
open Intl.Weekday

/- ECMA-402 (2026) §§9.2.2, 15.1.3 and 15.3.6.
   The alternative strings are independent negative controls.
   These theorems make no assertion about a specific engine. -/

def spell (t : String) : Expected := .text (ascii t)

def separates (f : Form) (i : Input) (expected alternative : String) : Prop :=
  verify ⟨f,[⟨i,spell expected⟩]⟩ = true ∧
  verify ⟨f,[⟨i,spell alternative⟩]⟩ = false

theorem typeYes : separates .rendered (.text (ascii "yes")) "en-u-fw-yes" "en-u-fw" := by
  constructor <;> kernel_rfl

theorem bareKey : separates .id (.text (ascii "en-u-fw")) "" "true" := by
  constructor <;> kernel_rfl

theorem numberNaN : separates .option .nan "nan" "NaN" := by
  constructor <;> kernel_rfl

example : fromOption (ascii "YES") = some (ascii "yes") := by kernel_rfl
example : fromOption (ascii "True") = some [] := by kernel_rfl
example : parseId (ascii "EN-U-FW") = some [] := by kernel_rfl
example : merge (ascii "en-u-fw-WED") (some (ascii "NaN")) = some (ascii "nan") := by kernel_rfl

#print axioms JsProof.Test262.IntlFirstDay.DeltaChecks.typeYes
#print axioms JsProof.Test262.IntlFirstDay.DeltaChecks.bareKey
#print axioms JsProof.Test262.IntlFirstDay.DeltaChecks.numberNaN
end JsProof.Test262.IntlFirstDay.DeltaChecks
