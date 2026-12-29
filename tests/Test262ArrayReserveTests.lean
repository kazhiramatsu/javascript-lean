import Test262Reflexivity
import Test262ArrayReserve

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArrayReserve.Checks
open Objects Values



def accepts (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | .error _ => false




-- Independent counter values, names and numeric observations. These
-- snippets are unit tests for the accepted language, not upstream files.
def mapTrial (power want : String) :=
  "var callCount=11;var obj={length:Math.pow(2," ++ power ++ ")};" ++
  "var cb=function(){ callCount+=1; };" ++
  "assert.throws(RangeError,function(){ Array.prototype.map.call(obj,cb); });" ++
  "assert.sameValue(callCount," ++ want ++ ");"

example : accepts (mapTrial "47" "11") = true := by kernel_rfl
example : accepts (mapTrial "31" "11") = false := by kernel_rfl
example : accepts (mapTrial "47" "0") = false := by kernel_rfl

def proxyTrial (transfer : String) :=
  "var array=[]; var maxLength=Math.pow(2,41); var callCount=4; " ++
  "var proxy=new Proxy(array,{get:function(_,name){" ++
  "if(name==='length'){ return maxLength; }" ++ transfer ++ "array[name];}," ++
  "set:function(){callCount+=1; return true;}});" ++
  "assert.throws(RangeError,function(){Array.prototype.splice.call(proxy,0);});" ++
  "assert.sameValue(callCount,4,'write barrier');"

example : accepts (proxyTrial "return ") = true := by kernel_rfl
example : accepts (proxyTrial "return/*\n*/") = false := by kernel_rfl

def firstRead (s : String) :=
  "get '" ++ s ++ "'(){throw new Test262Error('unexpected visit');},"

def splitTrial (hi : String) :=
  "var arrayLike={" ++ firstRead "0" ++ firstRead "4294967295" ++ firstRead "4294967296" ++
  "length:2**33};" ++
  "assert.throws(RangeError,function(){Array.prototype.with.call(arrayLike,0,0);});" ++
  "arrayLike.length=2**53+1;" ++
  "assert.throws(" ++ hi ++ ",function(){Array.prototype.toSpliced.call(arrayLike,0,0,1);});"

example : accepts (splitTrial "TypeError") = true := by kernel_rfl
example : accepts (splitTrial "RangeError") = false := by kernel_rfl


end JsProof.Test262.ArrayReserve.Checks
#print axioms JsProof.Objects.Reservation.runs
#print axioms JsProof.Objects.Reservation.every_budget
#print axioms JsProof.Objects.Reservation.invalid_length
#print axioms JsProof.Test262.ArrayReserve.distinct
#print axioms JsProof.Test262.ArrayReserve.proxy
#print axioms JsProof.Test262.ArrayReserve.no_proxy
#print axioms JsProof.Test262.ArrayReserve.Performed.type_boundary
#print axioms JsProof.Test262.ArrayReserve.Performed.range_boundary
#print axioms JsProof.Test262.ArrayReserve.passBoth
