import Test262Reflexivity
import Test262ProxyRemove

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ProxyRemove.Checks
open Objects Values




open GeneratorMeta (ascii key num flag)
open Assign (indexKey lengthKey)
open Objects.Proxies


def observed (m : Bool) (s : String) := match lexAll s with
  | .ok t => (parse t).any (verify m)
  | _ => false

def locked (finish : String) :=
  "var target={attr:17};var p=new Proxy(target,{deleteProperty:null});" ++
  "assert(delete p.notThere);assert(delete p.attr);" ++
  "assert.sameValue(Object.getOwnPropertyDescriptor(target,'attr'),undefined);" ++
  "Object.defineProperty(target,'attr',{configurable:false});" ++ finish

example : observed false (locked "assert(!delete p.attr);") = true := by kernel_rfl
example : observed true (locked "assert(!delete p.attr);") = false := by kernel_rfl
example : observed true (locked "assert(!Reflect.deleteProperty(p,'attr'));") = true := by kernel_rfl

def counter (n : Nat) : Section :=
  ⟨.counted (key "bar"),.null "deleteProperty",
   [.delete (key "bar") (.operator true),.delete (key "foo") .strictError,.calls n],true⟩

example : both [counter 2] = true := by kernel_rfl
example : both [counter 1] = false := by kernel_rfl

def wrapped :=
  "var stringTarget=new Proxy(new String('Q'),{});var stringProxy=new Proxy(stringTarget,{});" ++
  "assert.throws(TypeError,function(){'use strict';delete stringProxy[0];});" ++
  "var regExpTarget=new Proxy(/(?:)/g,{});var regExpProxy=new Proxy(regExpTarget,{});" ++
  "assert(!Reflect.deleteProperty(regExpProxy,'lastIndex'));"
example : observed true wrapped = true := by kernel_rfl

def arrayCase : Section := ⟨.array [9,15],.undefined "deleteProperty",
  [.delete (indexKey 1) (.operator true),.own (indexKey 1) false,.length 2],true⟩
example : both [arrayCase] = true := by kernel_rfl

#print axioms JsProof.Test262.ProxyRemove.disjoint
#print axioms JsProof.Test262.ProxyRemove.fallback
#print axioms JsProof.Test262.ProxyRemove.passOne
#print axioms JsProof.Test262.ProxyRemove.passBoth
end JsProof.Test262.ProxyRemove.Checks
