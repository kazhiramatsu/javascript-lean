import Test262Reflexivity
import Test262GeneratorAwait

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GeneratorAwait.Checks
open Objects Values




def accepts (s : String) (f := both) : Bool :=
  match lexAll s with
  | .ok ts => (parse ts).any f
  | _ => false

example : accepts "function foo(await){return await;}assert.sameValue(foo(31),31);" = true := by kernel_rfl
example : accepts "function foo(await){return await;}assert.sameValue(foo(31),41);" = false := by kernel_rfl
example : accepts "function foo(await){return/*\n*/await;}assert.sameValue(foo(7),7);" = false := by kernel_rfl
example : accepts "var await;async function foo(){function *bar(){await=7;}bar().next();}foo();assert.sameValue(await,7);" = true := by kernel_rfl
example : accepts "var await;async function foo(){function*bar(){await=7;}bar();}foo();assert.sameValue(await,7);" = false := by kernel_rfl
example : accepts "var await;async /*\r*/function foo(){function bar(){await=7;}bar();}foo();assert.sameValue(await,7);" = false := by kernel_rfl
example : accepts "var await=2;var fromParam,fromBody;class C{static{(function*(x=fromParam=await){fromBody=await;})().next();}}assert.sameValue(fromParam,2);assert.sameValue(fromBody,2);" = true := by kernel_rfl
example : accepts "var await=9;var fromParam,fromBody;class C{static{new(class{constructor(x=fromParam=await){fromBody=await;}});}}assert.sameValue(fromParam,9);assert.sameValue(fromBody,8);" = false := by kernel_rfl
example : accepts "try{yield=71;}catch(_){}" sloppy = true := by kernel_rfl
example : accepts "try{yield=71;}catch(_){}" = false := by kernel_rfl
example : (do readGlobal (← nested true true (GeneratorMeta.num 41))) = some (GeneratorMeta.num 41) := rfl
example : (reference .ordinary .undef).map Seen.events = some [.parameter,.body] := rfl
example : (reference .generator .undef).map Seen.events = some [.parameter,.suspend,.body] := rfl

#print axioms JsProof.Test262.GeneratorAwait.passBoth
#print axioms JsProof.Test262.GeneratorAwait.passSloppy
#print axioms JsProof.Test262.GeneratorAwait.resume
#print axioms JsProof.Test262.GeneratorAwait.permanent

end JsProof.Test262.GeneratorAwait.Checks
