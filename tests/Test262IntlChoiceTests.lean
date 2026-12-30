import Test262Reflexivity
import Test262IntlChoice

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlChoice.Checks
open Objects Values



open Objects.Intl.Options (ascii)
open Intl.Options.Choice (check textValue)

example : check .listStyle .missing (ascii "long") = true := by kernel_rfl
example : check .durationStyle .missing (ascii "long") = false := by kernel_rfl
example : check .relativeNumeric (.method (ascii "auto")) (ascii "auto") = true := by kernel_rfl
example : check .listStyle (.method (ascii "digital")) (ascii "digital") = false := by kernel_rfl
example : tail .granularity (some (ascii "phoneme")) = true := by kernel_rfl
example : tail .granularity (some (ascii "sentence")) = false := by kernel_rfl

example (id) (brands) (slots) (h) :
    execute .listType id .missing brands slots ≠ some (.normal (textValue (ascii "unit")),h) :=
  refute (ready (by kernel_rfl)) (Intl.Options.Choice.chosen
    (expected:=ascii "conjunction") (by kernel_rfl)) (by decide) _ _ _ _

def source (gap expected key : String) :=
  "const validOptions=[[{toString(){return" ++ gap ++ "'unit';}},'" ++ expected ++ "'],];" ++
  "for(const [validOption,expected] of validOptions){const lf=new Intl.ListFormat([]," ++
  "{'type':validOption});const resolvedOptions=lf.resolvedOptions();" ++
  "assert.sameValue(resolvedOptions." ++ key ++ ",expected);}"

def accept (gap expected key : String) :=
  match lexAll (source gap expected key) with
  | .ok ts => (parse ts).any verify
  | _ => false

example : accept "/**/" "unit" "type" = true := by kernel_rfl
example : accept "/**/" "unit" "style" = false := by kernel_rfl
example : accept "/**/" "conjunction" "type" = false := by kernel_rfl
example : accept "/*\n*/" "unit" "type" = false := by kernel_rfl

#print axioms JsProof.Objects.Intl.Options.Choice.pair
#print axioms JsProof.Objects.Intl.Options.Choice.chosen
#print axioms JsProof.Objects.Intl.Options.Choice.finished
#print axioms JsProof.Test262.IntlChoice.returns
#print axioms JsProof.Test262.IntlChoice.refute
#print axioms JsProof.Test262.IntlChoice.passBoth
end JsProof.Test262.IntlChoice.Checks
