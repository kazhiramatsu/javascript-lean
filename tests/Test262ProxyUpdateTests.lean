import Test262Reflexivity
import Test262ProxyUpdate

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ProxyUpdate.Checks
open Objects Values




open GeneratorMeta (ascii key num flag)
open Assign (indexKey lengthKey)
open Objects.Proxies


def observed (a : Bool) (s : String) := match lexAll s with
  | .ok t => (parse t).any (verify a)
  | _ => false

def logs (expected : String) :=
  "var getOwnPropertyKeys=[];var definePropertyKeys=[];" ++
  "var p=new Proxy({'22':true},{getOwnPropertyDescriptor:function(target,key){" ++
  "getOwnPropertyKeys.push(key);return Reflect.getOwnPropertyDescriptor(target,key);}," ++
  "defineProperty:function(target,key,desc){" ++
  "definePropertyKeys.push(key);return Reflect.defineProperty(target,key,desc);}});" ++
  "p[22]=true;p['22']=true;assert.compareArray(getOwnPropertyKeys,['22','22']);" ++
  "assert.compareArray(definePropertyKeys," ++ expected ++ ");" ++
  "getOwnPropertyKeys=[];definePropertyKeys=[];p.foo=9;" ++
  "assert.compareArray(getOwnPropertyKeys,['foo']);assert.compareArray(definePropertyKeys,['foo']);"
example : observed true (logs "['22','22']") = true := by kernel_rfl
example : observed true (logs "['22']") = false := by kernel_rfl

def setterCase (wrong : Bool) : Section :=
  ⟨.capture,.null "set",[.assign .direct (key "attr") (num 9) .normal,.context false,
    .assign .siblingChild (key "attr") (num 8) .normal,.context (!wrong)],false⟩

example : verify false [setterCase false] = true := by kernel_rfl
example : verify false [setterCase true] = false := by kernel_rfl

def resize : Section :=
  ⟨.array [8,5],.null "set",[.assign .direct lengthKey (num 0) .normal,.empty,.prevent,
    .assign .direct (indexKey 1) (num 8) .strictError,
    .assign .direct (key "foo") (num 1) (.reflect false)],true⟩

example : verify true [resize] = true := by kernel_rfl

def stores : Section :=
  ⟨.string (ascii "a"),.absent,[.assign .direct (indexKey 3) (num 5) .normal,
    .target (indexKey 3) (num 5),.assign .direct (indexKey 0) (num 5) (.reflect false)],true⟩

example : verify false [stores] = true := by kernel_rfl

def nested (tag : String) :=
  "var func=function(){};var funcTarget=new Proxy(func,{});var funcProxy=new Proxy(funcTarget,{});" ++
  "assert.throws(TypeError,function(){'use strict';funcProxy.length=99;});" ++
  "var trapCalls=0;var target=new Proxy({},{set:function(_target,key){trapCalls++;" ++
  "return key " ++ tag ++ " 'bar';}});var proxy=new Proxy(target,{set:null});" ++
  "assert(Reflect.set(Object.create(proxy),'bar',6));assert.sameValue(trapCalls,1);"
example : observed false (nested "===") = true := by kernel_rfl
example : observed false (nested "== =") = false := by kernel_rfl
example : observed false (nested "==") = false := by kernel_rfl

#print axioms JsProof.Objects.Proxies.Forward.Mutations.setter
#print axioms JsProof.Objects.Proxies.Forward.Mutations.same_value
#print axioms JsProof.Objects.Proxies.Forward.Mutations.new_key
#print axioms JsProof.Test262.ProxyUpdate.passBoth

end JsProof.Test262.ProxyUpdate.Checks
