import Test262Reflexivity
import Test262TypedRABExhausted

set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedRABExhausted.Checks
open Objects

def accepts (source : String) : Bool :=
  match lexAll source with
  | .error _ => false
  | .ok ts => (parse ts).any verify

def before := "let rab=new ArrayBuffer(2,{maxByteLength:6});let ta=new Int8Array(rab,2);assert.sameValue(ta.length,0);assert.sameValue(ta.byteOffset,2);let it=ta.values();let r;"
def closed := "r=it.next();assert.sameValue(r.done,true);assert.sameValue(r.value,undefined);"
def openAgain := "r=it.next();assert.sameValue(r.done,false);assert.sameValue(r.value,0);"

example : accepts (before ++ closed ++ "rab.resize(0);" ++ closed) = true := by kernel_rfl
example : accepts (before ++ "rab.resize(0);" ++ closed) = false := by kernel_rfl
example : accepts (before ++ closed ++ "rab.resize(6);" ++ openAgain ++ closed) = false :=
  by kernel_rfl
example : accepts (before ++ closed ++ "rab.resize(7);" ++ closed) = false := by kernel_rfl
example : accepts (before ++ closed ++ "r=it.next()") = false := by kernel_rfl

#print axioms JsProof.Test262.TypedRABExhausted.passBoth
#print axioms JsProof.Test262.TypedRABExhausted.after_done
#print axioms JsProof.Test262.TypedRABExhausted.wrote
end JsProof.Test262.TypedRABExhausted.Checks
