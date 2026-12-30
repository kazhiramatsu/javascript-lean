import Test262Reflexivity
import Test262IntlTaintedIndex

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlTaintedIndex.Checks
open Objects Values



open Intl.Options (ascii)
open Intl.BareTag (und)
example : Passed ⟨ascii "1",.dateTime,und⟩ := verified (by kernel_rfl)
example : verify ⟨ascii "1",.display,und⟩ = false := by kernel_rfl
example : verify ⟨ascii "0",.collator,und⟩ = false := by kernel_rfl
example : verify ⟨ascii "1",.plural,ascii "!!!"⟩ = false := by kernel_rfl
example : ∀ v, Objects.set poison (made .number) freshId (Assign.indexKey 1) v (.object freshId) 3 =
    some (.throwValue (.object (made .number).nodes.length),
      ((made .number).allocate {prototype:=some errorProto}).2) := (installed _).abrupt

def accepts (expression : String) : Bool :=
  let code := "taintDataProperty(Object.prototype,'1');" ++ expression ++ ";"
  match lexAll code with
  | .ok ts => match parse ts with
    | some p => verify p
    | none => false
  | _ => false

example : accepts "new Intl.PluralRules('und')" = true := by kernel_rfl
example : accepts "Intl.PluralRules.supportedLocalesOf('und')" = false := by kernel_rfl
example : accepts "new Intl.NumberFormat('und',{})" = false := by kernel_rfl

#print axioms JsProof.Test262.IntlTaintedIndex.passBoth
end JsProof.Test262.IntlTaintedIndex.Checks
