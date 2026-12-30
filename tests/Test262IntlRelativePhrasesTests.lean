import Test262Reflexivity
import Test262IntlRelativePhrases

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlRelativePhrases.Checks
open Objects Values
open Intl.Options (ascii)
open Intl.Phrase

example : formatted .signed .english .second .minusOne =
    ascii "-1 second ago" := by kernel_rfl
example : formatted .magnitude .english .second .minusOne =
    ascii "1 second ago" := by kernel_rfl
example : formatted .signed .automatic .second .minusZero = ascii "now" := by kernel_rfl
example : formatted .signed .english .second .minusZero =
    ascii "0 seconds ago" := by kernel_rfl
example : formatted .signed .english .second .zero =
    ascii "in 0 seconds" := by kernel_rfl
example : formatted .signed .automatic .day .minusOne =
    ascii "yesterday" := by kernel_rfl
example : formatted .signed .polish .minute .fraction =
    ascii "za 123" ++ 160::ascii "456,78 minuty" := by kernel_rfl
example : formatted .signed .polishShort .hour .minusThousand =
    ascii "-1000 godz. temu" := by kernel_rfl

def minimal (array : Bool) (row : Row) (c : Check) :=
  let p : Program := ⟨.english,array,[row],[c]⟩
  agrees p row c

def row : Row := ⟨.second,.all (ascii "second"),[]⟩

example : minimal false row ⟨.minusOne,.string (.fixed (ascii "1 second ago"))⟩ =
    true := by kernel_rfl
example : minimal false row ⟨.minusOne,.string (.fixed (ascii "-1 second ago"))⟩ =
    false := by kernel_rfl

def rendered : List Field := [⟨ascii "integer",.fixed [49],true⟩,
  ⟨ascii "literal",.template [32] none (ascii " ago"),false⟩]

example : minimal true row ⟨.minusOne,.parts none rendered⟩ = true := by kernel_rfl
example : minimal true row ⟨.minusOne,.parts none (rendered.map
    fun f => { f with includesUnit:=false })⟩ = false := by kernel_rfl
example : verify ⟨.english,true,[row],[]⟩ = false := by kernel_rfl

def readOne (src : String) : Bool :=
  match lexAll src with
  | .ok ts => match Read.check .longEN false false ts with
    | some (x,[]) => minimal false row x
    | _ => false
  | _ => false

example : readOne "assert.sameValue(rtf.format(-1,unit),`1 ${unit} ago`);" =
    true := by kernel_rfl
example : readOne "assert.sameValue(rtf.format(-1,unit),`1 ${unit.foo} ago`);" =
    false := by kernel_rfl
example : readOne "assert.sameValue(rtf.format(-1,unit),`1 ${unit} ago`);x();" =
    false := by kernel_rfl

#print axioms JsProof.Test262.IntlRelativePhrases.Checks.Sample.binary64
#print axioms JsProof.Test262.IntlRelativePhrases.Checks.Sample.fixed
#print axioms JsProof.Test262.IntlRelativePhrases.Checks.accepted
#print axioms JsProof.Test262.IntlRelativePhrases.Checks.allocated
#print axioms JsProof.Test262.IntlRelativePhrases.Checks.distinct
#print axioms JsProof.Test262.IntlRelativePhrases.passBoth
end JsProof.Test262.IntlRelativePhrases.Checks
