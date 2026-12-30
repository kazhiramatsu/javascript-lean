import Test262IntlMathSingle

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlMathSingle.Checks
open Objects Values
open Intl.MathSingle
open Conversion.Exotic (argument)
open Intl.Options (ascii)

example : check (.text (ascii "0005"),.number (.ofNat 5)) = true := by kernel_rfl
example : check (.flag false,.null) = true := by kernel_rfl
example : check (.text (ascii "-0"),.number .posZero) = false := by kernel_rfl
example : check (.text (ascii "5.25"),.text (ascii "5.25")) = false := by rfl
example : check (.text (ascii "-Infinity"),.number .negInfinity) = true := by kernel_rfl
example : check (.text (ascii "foo"),.number .nan) = true := by kernel_rfl
example : verify false (.defaults true) = false := by rfl
example : verify true (.defaults true) = true := by rfl
example : verify true (.table true [(.null,.flag false)]) = false := by rfl
example : verify false (.table true []) = false := by rfl
example : invoke (readyAt 1) arrow dummy [argument (some .number)] =
    some (.normal (num (.ofNat 2)),readyAt 2) := increments (by decide)
example : invoke (readyAt 0) arrow dummy [argument none] =
    some (.normal (num .nan),readyAt 0) := rfl

def folded (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify false)
  | _ => false

def pair (input hint left right : String) :=
  "const toNumberResults=[[" ++ input ++ "]]; const nf=new Intl.NumberFormat();" ++
  "toNumberResults.forEach(pair=>{const [value,result]=pair;" ++
  "assert.sameValue(nf.format(value),nf.format(result));});" ++
  "let count=0; const dummy={}; dummy[Symbol.toPrimitive]=hint=>(hint==='" ++
  hint ++ "'? ++count:NaN); assert.sameValue(nf.format(" ++ left ++ "),nf.format(" ++ right ++
  "));assert.sameValue(count,1);assert.throws(TypeError,()=>nf.format(Symbol())," ++
  "\"ToNumber(arg) throws a TypeError when arg is of type 'Symbol'\");"

example : folded (pair "'7',7" "number" "dummy" "count") = true := by kernel_rfl
example : folded (pair "'7',8" "number" "dummy" "count") = false := by kernel_rfl
example : folded (pair "false,0" "default" "dummy" "count") = false := by kernel_rfl
example : folded (pair "true,1" "number" "count" "dummy") = false := by kernel_rfl
example : (scan 8 false (bytes "\n=>")).bind IntlDateFraction.arrow = none := by rfl
example : (scan 8 false (bytes "\n++")).bind (IntlDateFraction.immediate [.increment]) = none := by rfl

end JsProof.Test262.IntlMathSingle.Checks

#print axioms JsProof.Test262.IntlMathSingle.passBoth
#print axioms JsProof.Test262.IntlMathSingle.verified
#print axioms JsProof.Test262.IntlMathSingle.observed
#print axioms JsProof.Test262.IntlMathSingle.counted
#print axioms JsProof.Objects.Intl.MathSingle.rejected
#print axioms JsProof.Objects.Intl.MathSingle.cached
