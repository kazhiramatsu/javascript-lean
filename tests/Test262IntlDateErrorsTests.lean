import Test262Reflexivity
import Test262IntlDateErrors

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlDateErrors.Checks
open Objects Values




def accepts (s : String) : Bool :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | .error _ => false

def constructor := "var dtf = new Intl.DateTimeFormat(['pt-BR']);"
def assertion (error expr : String) := "assert.throws(" ++ error ++
    ", function() { dtf.formatToParts(" ++ expr ++ "); });"
def poison := "var obj1={valueOf:function(){throw new Test262Error();}};" ++
  "var obj2={toString:function(){throw new Test262Error();}};"

example : accepts (constructor ++ assertion "RangeError" "'invalid'") = true := by kernel_rfl
example : accepts (constructor ++ assertion "RangeError" "undefined") = false := by kernel_rfl
example : accepts (constructor ++ assertion "RangeError" "'42'") = false := by kernel_rfl
example : accepts (constructor ++ assertion "TypeError" "s") = false := by kernel_rfl
example : accepts (poison ++ constructor ++ assertion "Test262Error" "obj2" ++
    "var s = Symbol('1');" ++ assertion "TypeError" "s") = true := by kernel_rfl
example : accepts (poison ++ constructor ++ assertion "RangeError" "obj1") = false := by kernel_rfl

example : verify (.bound [.negInfinity,.nan,.posInfinity]) = true := by kernel_rfl
example : verify (.bound [.nan,.negZero]) = false := by kernel_rfl
example : verify (.parts [⟨.literal (.text [108,111,108]),.rangeError⟩]) = true := by kernel_rfl

#print axioms JsProof.Test262.IntlDateErrors.passBoth
end JsProof.Test262.IntlDateErrors.Checks
