import Test262Reflexivity
import Test262IntlDateConflict

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlDateConflict.Checks
open Objects Values
open Intl.Options (ascii)
open Intl.DateConflict

def sample (x : Input) (style : String) : Program :=
  ⟨true,[⟨.digits,x,.time,ascii style⟩]⟩

example : verify (sample (.number 2) "medium") = true := by kernel_rfl
example : verify (sample (.number 0) "medium") = false := by kernel_rfl
example : verify (sample (.number 2) "wide") = false := by kernel_rfl
example : verify ⟨false,[]⟩ = false := by kernel_rfl
example : valid ⟨.month,.string (ascii "narrow"),.date,ascii "full"⟩ = true := by kernel_rfl
example : valid ⟨.year,.string (ascii "narrow"),.date,ascii "full"⟩ = false := by kernel_rfl

example : label true ⟨.digits,.number 3,.time,ascii "short"⟩ =
    ascii "new Intl.DateTimeFormat(\"en\", { fractionalSecondDigits: \"3\",  timeStyle: \"short\" }) throws TypeError" :=
  by kernel_rfl
example : Read.message .date = IntlNumeral.Read.template
    "new Intl.DateTimeFormat(\"en\", { ${option}: \"${value}\",  dateStyle: \"short\" }) throws TypeError" :=
  by kernel_rfl

def single (s : String) : Bool :=
  match lexAll s with
  | .ok ts => (Read.entry ts).any fun p => p.2.isEmpty && valid p.1
  | _ => false
example : single "optionsThrow({timeStyle:'short',month:'narrow'},'timeStyle-month');" = true :=
  by kernel_rfl
example : single "optionsThrow({timeStyle:'short',month:'narrow'},'dateStyle-month');" = false :=
  by kernel_rfl
example : single "optionsThrow({timeStyle:'short',month:'narrow'},'timeStyle-month'); extra()" = false :=
  by kernel_rfl
example : single "optionsThrow({timeStyle:'short',timeStyle:'narrow'},'timeStyle-timeStyle');" = false :=
  by kernel_rfl

#print axioms JsProof.Objects.Intl.DateConflict.all
#print axioms JsProof.Test262.IntlDateConflict.diagnostic
#print axioms JsProof.Test262.IntlDateConflict.passBoth
end JsProof.Test262.IntlDateConflict.Checks
