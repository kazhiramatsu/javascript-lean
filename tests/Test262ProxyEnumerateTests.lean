import Test262Reflexivity
import Test262ProxyEnumerate

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ProxyEnumerate.Checks
open Objects Values




open GeneratorMeta (ascii key num flag)
open Assign (indexKey lengthKey)
open Objects.Proxies



def data (keys : List Key) : Program :=
  ⟨[93,17],keys,[num 93,num 17],[(num 93,false),(num 17,false),(.undef,true)]⟩

example : verify (data [indexKey 0,indexKey 1]) = true := by kernel_rfl
example : verify (data [indexKey 1,indexKey 0]) = false := by kernel_rfl

example : verify {(data [indexKey 0,indexKey 1]) with steps := [(num 93,false)]} = false := by
  kernel_rfl

def scriptCase :=
  "var x;var target=[3,7];var p=new Proxy(target,{enumerate:function(){" ++
  "throw new Test262Error('not called');}});var forInResults=[];" ++
  "for(x in p){forInResults.push(x);}assert.compareArray(forInResults,['0','1']);" ++
  "var forOfResults=[];for(x of p){forOfResults.push(x);}assert.compareArray(forOfResults,[3,7]);" ++
  "var itor=p[Symbol.iterator]();var next=itor.next();assert.sameValue(next.value,3);" ++
  "assert.sameValue(next.done,false);next=itor.next();assert.sameValue(next.value,7);" ++
  "assert.sameValue(next.done,false);next=itor.next();assert.sameValue(next.value,undefined);" ++
  "assert.sameValue(next.done,true);"

def selected := match lexAll scriptCase with
  | .ok t => (parse t).any verify
  | _ => false

example : selected = true := by kernel_rfl

#print axioms JsProof.Test262.ProxyEnumerate.boundary
#print axioms JsProof.Test262.ProxyEnumerate.diagnoseBoth
end JsProof.Test262.ProxyEnumerate.Checks
