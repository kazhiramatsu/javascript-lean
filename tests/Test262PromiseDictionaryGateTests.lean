import Test262Reflexivity
import Test262PromiseDictionaryGate

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.PromiseDictionaryGate.Checks
open Objects Values


open GeneratorMeta (ascii)

def accepts (s : String) :=
  match lexAll s with
  | .ok t => (parse t).any verify
  | _ => false

def control (n : String) :=
  "var checkPoint='';function fn7(executor){ checkPoint += 'x';executor(undefined); }" ++
  "Object.defineProperty(fn7,'resolve',{get(){throw new Test262Error();}});" ++
  "assert.throws(TypeError,function(){Promise.allKeyed.call(fn7,{});});" ++
  "assert.sameValue(checkPoint,'" ++ n ++ "');"

example : accepts (control "x") = true := by kernel_rfl
example : accepts (control "y") = false := by kernel_rfl
example : accepts "assert.throws(Test262Error,function(){Promise.allSettledKeyed.call(eval);});" = false := by kernel_rfl
example : accepts "assert.throws(TypeError,function(){Promise.allSettledKeyed.call(eval);},'control');" = true := by kernel_rfl
example : accepts "var CustomPromise = function(){throw new Test262Error;}; assert.throws(Test262Error,function(){Promise.allKeyed.call(CustomPromise,{});},'control');" = true := by kernel_rfl
example : permitsLookup [.invoke (.both .callback .callback)] = true := rfl
example : permitsLookup [.invoke (.both .callback .callback),.invoke .noArgs] = false := rfl
example : verify (.sequence [⟨.all,[.invoke (.both .callback .callback)],[]⟩]) = false := rfl
example : verify (.constructed .settled ⟨1,ascii "function",2⟩) = true := by kernel_rfl
example : verify (.constructed .all ⟨1,ascii "function",1⟩) = false := by kernel_rfl
example : verify (.constructed .all ⟨2,ascii "function",2⟩) = false := by kernel_rfl

#print axioms JsProof.Test262.PromiseDictionaryGate.passBoth
#print axioms JsProof.Test262.PromiseDictionaryGate.before_lookup
end JsProof.Test262.PromiseDictionaryGate.Checks
