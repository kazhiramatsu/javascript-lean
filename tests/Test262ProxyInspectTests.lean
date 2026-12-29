import Test262Reflexivity
import Test262ProxyInspect

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ProxyInspect.Checks
open Objects Values




open GeneratorMeta (ascii key num flag)
open Assign (indexKey lengthKey)
open Objects.Proxies



def seen (kind : Support) (s : String) := match lexAll s with
  | .ok t => (parse t).any (verify kind)
  | _ => false

def change (name : String) :=
  "var target={};var p=new Proxy(target,{defineProperty:function(t,prop,desc){" ++
  "return Object.defineProperty(t,prop,desc);}});" ++
  "var result=Reflect.defineProperty(p,'attr',{value:77,configurable:true,writable:true});" ++
  "assert.sameValue(result,true);verifyEqualTo(target,'attr',77);" ++
  "verifyProperty(target,'attr',{writable:true,configurable:true});" ++
  "result=Reflect.defineProperty(p,'attr',{value:62});assert.sameValue(result,true);" ++
  "verifyEqualTo(target,'attr',62);verifyProperty(target,'attr',{writable:" ++ name ++ "});"

example : seen .helpers (change "false") = true := by kernel_rfl
example : seen .helpers (change "true") = false := by kernel_rfl

def virtualCase (del : String) (e c : Bool) : Section :=
  ⟨.virtual (key "bar") (key del) e c,.absent,
    [.verify true (key "bar") .binding,.verify true (key "bar") .missing],true⟩

example : verify .helpers [virtualCase "bar" false true] = true := by kernel_rfl
example : verify .helpers [virtualCase "foo" false true] = false := by kernel_rfl
example : verify .helpers [virtualCase "bar" true true] = false := by kernel_rfl
example : verify .helpers [virtualCase "bar" false false] = false := by kernel_rfl

def index : Section :=
  ⟨.array [],.null "defineProperty",
    [.define true (indexKey 0) {value := some (num 18)} .standard,
     .array [num 18],
     .define true lengthKey {getter := some (some ProxyQuery.getterId)} .throws],true⟩
example : verify .compare [index] = true := by kernel_rfl

def inspectArray :=
  "var arrayTarget=new Proxy([8],{});var arrayProxy=new Proxy(arrayTarget,{});" ++
  "verifyProperty(arrayProxy,'0',{writable:true,value:8,configurable:true,enumerable:true});" ++
  "verifyProperty(arrayProxy,'length',{value:1,configurable:false});" ++
  "var regExpTarget=new Proxy(/(?:)/,{});var regExpProxy=new Proxy(regExpTarget,{});" ++
  "verifyProperty(regExpProxy,'lastIndex',{writable:true,configurable:false});"
example : seen .helpers inspectArray = true := by kernel_rfl

def inspectString :=
  "var stringTarget=new Proxy(new String('x'),{});var stringProxy=new Proxy(stringTarget,{});" ++
  "verifyProperty(stringProxy,'0',{value:'x',writable:false,enumerable:true,configurable:false});" ++
  "verifyProperty(stringProxy,'length',{value:1,writable:false,configurable:false});" ++
  "var functionTarget=new Proxy(function(){},{});var functionProxy=new Proxy(functionTarget,{});" ++
  "verifyProperty(functionProxy,'prototype',{writable:true,enumerable:false,configurable:false});"
example : seen .helpers inspectString = true := by kernel_rfl

#print axioms JsProof.Objects.Proxies.Forward.Mutations.cannot_fake_lock
#print axioms JsProof.Objects.Proxies.Forward.Mutations.post_report
#print axioms JsProof.Test262.ProxyInspect.restored
#print axioms JsProof.Test262.ProxyInspect.probed
#print axioms JsProof.Test262.ProxyInspect.passBoth
end JsProof.Test262.ProxyInspect.Checks
