import Test262Reflexivity
import Test262UsingInvalid

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.UsingInvalid.Checks
open Objects Values






def accepted (h : Bool) (s : String) : Bool :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify h)
  | _ => false

def direct (arg : String) :=
  "assert.throws(TypeError,function(){using x=" ++ arg ++ ";});"

def deferred (arg : String) :=
  "asyncTest(async function(){await assert.throwsAsync(TypeError,async function(){await using x=" ++ arg ++ ";});});"

example : accepted false (direct "{[Symbol.dispose]:false}") = true := by kernel_rfl
example : accepted false (direct "null") = false := by kernel_rfl
example : accepted false (direct "{[Symbol.dispose](){}}") = false := by kernel_rfl
example : accepted false (direct "s") = false := by kernel_rfl
example : accepted false ("var s=Symbol();" ++ direct "s" ++ direct "s") = false := by kernel_rfl
example : accepted true (deferred "{[Symbol.asyncDispose]:null}") = true := by kernel_rfl
example : accepted true (deferred "{[Symbol.dispose]:1}") = true := by kernel_rfl
example : accepted true (deferred "{[Symbol.dispose]:undefined,unrelated:1}") = false := by kernel_rfl
example : accepted true (deferred "{[Symbol.keyFor]:1}") = false := by kernel_rfl
example : accepted false (deferred "{}") = false := by kernel_rfl

def many (a : Bool) : Program :=
  ⟨a,[.primitive .one,.vacant,.object .sync (.nullish true),
    .object .sync (.invalid (.bool false)),.object .sync (.invalid .symbol)]⟩
example : verify false (many false) = true := by kernel_rfl
example : verify true (many true) = true := by kernel_rfl
#print axioms JsProof.Test262.UsingInvalid.passBoth
end JsProof.Test262.UsingInvalid.Checks
