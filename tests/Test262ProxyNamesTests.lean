import Test262Reflexivity
import Test262ProxyNames

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ProxyNames.Checks
open Objects Values




open GeneratorMeta (ascii key num flag)
open Assign (indexKey lengthKey)
open Objects.Proxies



def observed (s : String) := match lexAll s with
  | .ok t => (parse t).any (verify true)
  | _ => false

def trapResult (tail : String) :=
  "var trapResult=[Symbol()," ++ tail ++ "];" ++
  "var target=new Proxy([],{ownKeys:function(_target){return trapResult;}});" ++
  "var proxy=new Proxy(target,{ownKeys:null});" ++
  "assert.compareArray(Reflect.ownKeys(proxy),trapResult);"

example : observed (trapResult "'8','foo','length'") = true := by kernel_rfl
example : observed (trapResult "'8','foo'") = false := by kernel_rfl
example : observed (trapResult "'length','8','8'") = false := by kernel_rfl

def symbolString (keys : String) :=
  "var sym=Symbol();var string=new String('W');string[sym]=false;" ++
  "var stringTarget=new Proxy(string,{});var stringProxy=new Proxy(stringTarget,{});" ++
  "assert.compareArray(Reflect.ownKeys(stringProxy),[" ++ keys ++ "]);"
example : observed (symbolString "'0','length',sym") = true := by kernel_rfl
example : observed (symbolString "sym,'0','length'") = false := by kernel_rfl

def sorted (want : List Key) : Program :=
  ⟨.mixed (key "9") (key "2") (num 7) (num 8) (num 4),.null "ownKeys",.enumerable want,true⟩

example : verify true (sorted [key "2",key "9",key "foo",key "bar"]) = true := by kernel_rfl
example : verify true (sorted [key "foo",key "9",key "bar",key "2"]) = false := by kernel_rfl
example : verify false ⟨.pair (num 8) (num 9),.absent,.names (ascii "foo") (ascii "bar") 2,false⟩ =
    true := by kernel_rfl

#print axioms JsProof.Objects.Proxies.Forward.Names.duplicate
#print axioms JsProof.Objects.Proxies.Forward.Names.missing_fixed
#print axioms JsProof.Objects.Proxies.Forward.Names.exact_order
#print axioms JsProof.Test262.ProxyNames.passBoth
end JsProof.Test262.ProxyNames.Checks
