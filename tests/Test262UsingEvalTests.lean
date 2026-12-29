import Test262Reflexivity
import Test262UsingEval

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.UsingEval.Checks
open Objects Values



def accepts (a : Bool) (src : String) : Bool :=
  match lexAll src with
  | .ok ts => (parse ts).any (verify a)
  | .error _ => false

def inner (a : Bool) (src : String) := verify a ⟨a,GeneratorMeta.ascii src⟩

example : inner false "using x=null; " = true := by kernel_rfl
example : inner true "await using x=null;" = true := by kernel_rfl
example : inner true "await\nusing x=null;" = false := by kernel_rfl
example : inner false "using\nx=null;" = false := by kernel_rfl
example : inner false "{using x=null;}" = false := by kernel_rfl
example : inner false "using[x]=null;" = false := by kernel_rfl
example : inner false "using x=null;x" = false := by kernel_rfl
example : inner false "using x=null" = false := by kernel_rfl
example : inner false "using x=unknown;" = false := by kernel_rfl
example : accepts false
    "assert.throws(SyntaxError,function(){eval('using x=n\\u0075ll;');});" = true := by kernel_rfl
example : accepts false
    "assert.throws(TypeError,function(){eval('using x=null;');});" = false := by kernel_rfl
example : accepts false
    "assert.throws(SyntaxError,function(){(0,eval)('using x=null;');});" = false := by kernel_rfl
example : accepts true
    "asyncTest(async function(){await assert.throwsAsync(SyntaxError,async function(){eval('await using x=null;')});});" = true := by kernel_rfl

#print axioms JsProof.Test262.UsingEval.passBoth
end JsProof.Test262.UsingEval.Checks
