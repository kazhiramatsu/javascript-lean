import Test262Reflexivity
import Test262ArrayHigh

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArrayHigh.Checks
open Objects Values



def accepts (lists : Bool) (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify lists)
  | .error _ => false




def edge (missing : String) :=
  "var arrayLike={'9007199254740990':'endpoint',length:Infinity};" ++
  "var value=Array.prototype.pop.call(arrayLike);" ++
  "assert.sameValue(value,'endpoint');" ++
  "assert.sameValue('9007199254740990' in arrayLike," ++ missing ++ ");" ++
  "assert.sameValue(arrayLike.length,2**53-2);" ++
  "Array.prototype.push.call(arrayLike,'again');" ++
  "assert.sameValue(arrayLike['9007199254740990'],'again');"

example : accepts false (edge "false") = true := by kernel_rfl
example : accepts false (edge "true") = false := by kernel_rfl

def capTest (rhs : String) :=
  "var arrayLike={};arrayLike.length=" ++ rhs ++ ";" ++
  "assert.throws(TypeError,function(){Array.prototype.unshift.call(arrayLike,77);});"

example : accepts false (capTest "2**53+1") = true := by kernel_rfl
example : accepts false (capTest "2**53-2") = false := by kernel_rfl

def grouped (result : String) :=
  "var arrayLike={ '9007199254740990':'kept', length:2**53+16 };" ++
  "var result=Array.prototype.toSpliced.call(arrayLike,0,2**53-3);" ++
  "assert.sameValue(result.length,2);assert.compareArray(result,[" ++ result ++ "]);"

example : accepts true (grouped "undefined,'kept'") = true := by kernel_rfl
example : accepts false (grouped "undefined,'kept'") = false := by kernel_rfl

def sliced (field : String) :=
  "var array=[];array['9007199254740990']='last';" ++
  "var proxy=new Proxy(array,{get(t,pk,r){if(pk==='length') return 2 ** 53;" ++
  "return Reflect.get(t,pk,r);}});" ++
  "var result=Array.prototype.slice.call(proxy,-1);" ++
  "assert.compareArray(result,['" ++ field ++ "']);"

example : accepts true (sliced "last") = true := by kernel_rfl

end JsProof.Test262.ArrayHigh.Checks
#print axioms JsProof.Objects.ArrayEnds.Limit.popped
#print axioms JsProof.Objects.ArrayEnds.Limit.full
#print axioms JsProof.Objects.ArrayEnds.Limit.empty_unshift
#print axioms JsProof.Test262.ArrayHigh.deleted
#print axioms JsProof.Test262.ArrayHigh.assigned
#print axioms JsProof.Test262.ArrayHigh.Operation.run_iff
#print axioms JsProof.Test262.ArrayHigh.passBoth
