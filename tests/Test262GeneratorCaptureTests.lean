import Test262Reflexivity
import Test262GeneratorCapture

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GeneratorCapture.Checks
open Objects Values




def accepts (group : Group) (strict : Bool) (s : String) : Bool :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify group strict)
  | _ => false

def arguments (typeName : String) :=
  "var args;function*f(x=args=arguments){let arguments;}f().next();" ++
  "assert.sameValue(typeof args,'" ++ typeName ++ "');assert.sameValue(args.length,0);"
example : accepts .arguments false (arguments "object") = true := by kernel_rfl
example : accepts .arguments false (arguments "function") = false := by kernel_rfl
example : accepts .arguments true (arguments "object") = false := by kernel_rfl

def closing (result : String) :=
  "var probe;var func=function*g(){probe=function(){return g;};};" ++
  "var g='outer';func().next();assert.sameValue(g,'outer');assert.sameValue(probe()," ++ result ++ ");"
example : accepts .closed false (closing "func") = true := by kernel_rfl
example : accepts .closed true (closing "'outer'") = false := by kernel_rfl

def setters (catches : Bool) : Program := .named ⟨true,true,"f",[49,50],
  [.check .before (.literal (.text [49,50])), .setNull .before false,
   .check .before (.literal .null), .setNull .parameter catches, .check .parameter .self,
   .setNull .body catches,.check .body .self]⟩

example : verify .setters true (setters true) = true := by kernel_rfl
example : verify .setters false (setters false) = true := by kernel_rfl
example : verify .setters true (setters false) = false := by kernel_rfl
example : verify .setters false (setters true) = false := by kernel_rfl

#print axioms JsProof.Test262.GeneratorEnter.ran
#print axioms JsProof.Test262.GeneratorEnter.accessed
#print axioms JsProof.Test262.GeneratorCapture.expression_wins
#print axioms JsProof.Test262.GeneratorCapture.shadowing
#print axioms JsProof.Test262.GeneratorCapture.Captured.provided
#print axioms JsProof.Test262.GeneratorCapture.Captured.saved
#print axioms JsProof.Test262.GeneratorCapture.Captured.prepared
#print axioms JsProof.Test262.GeneratorCapture.Captured.retained
#print axioms JsProof.Test262.GeneratorCapture.Captured.observed
#print axioms JsProof.Test262.GeneratorCapture.Names.created
#print axioms JsProof.Test262.GeneratorCapture.Names.remains
#print axioms JsProof.Test262.GeneratorCapture.Names.checked
#print axioms JsProof.Test262.GeneratorCapture.verified
#print axioms JsProof.Test262.GeneratorCapture.pass
#print axioms JsProof.Test262.GeneratorCapture.passBoth
end JsProof.Test262.GeneratorCapture.Checks
