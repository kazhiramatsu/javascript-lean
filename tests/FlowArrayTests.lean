import FlowSpecs
import Test262Reflexivity

/-! Closed source-to-execution controls. In particular a missing derivation,
an incomplete search and an abrupt JavaScript completion are distinct. -/
set_option maxHeartbeats 12000000
set_option maxRecDepth 28000
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.ArrayTests

private inductive Observation where
  | parsedError
  | blocked (reason : String)
  | exhausted
  | done (out : Reply)

private def observe (s : String) : Observation :=
  match parse s with
  | .error _ => .parsedError
  | .ok m => match execute m 96 "go" [] with
    | .done out _ => .done out
    | .blocked reason => .blocked reason
    | .exhausted => .exhausted

theorem sparse :
    observe "function f(x,k,a){return a[k]===x && this.x===1n?x+1n:0n} function go(){let a=[,3n,,];let r=a.map(f,{x:1n});return Array.isArray(r) && r!==a && r.length===3 && !Object.hasOwn(r,0) && r[1]===4n && !Object.hasOwn(r,2)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem filter_dense :
    observe "function ok(x){return x>1n} function go(){let a=[3n,,1n,2n];let b=a.filter(ok);return b.length===2 && b[0]===3n && b[1]===2n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem some_stops :
    observe "function f(x){if(x===2n)throw 9n;return true} function go(){return [,1n,2n].some(f)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem every_stops :
    observe "function f(x){if(x===2n)throw 9n;return false} function go(){return ![1n,2n].every(f)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem snapshot :
    observe "function f(x,k,a){a[1]=4n;a[3]=1n;this.sum+=x} function go(){let o={sum:0n};let a=[1n,,2n];return a.forEach(f,o)===undefined && o.sum===7n && a.length===4}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem shrink :
    observe "function f(x,k,a){a.length=1;return x} function go(){let a=[1n,2n];let b=a.map(f);return a.length===1 && b.length===2 && b[0]===1n && !Object.hasOwn(b,1)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem find_holes :
    observe "function p(x,k){return k===0 && x===undefined} function go(){let a=[,2n];return a.findIndex(p)===0 && a.find(p)===undefined && !a.some(p)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem reverse_find :
    observe "function p(x){return x===1n} function go(){let a=[1n,,1n,2n];return a.findLast(p)===1n && a.findLastIndex(p)===2}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem fold :
    observe "function diff(a,x){return a-x} function go(){let a=[,1n,,3n,];return a.reduce(diff)===-2n && a.reduceRight(diff)===2n && a.reduce(diff,9n)===5n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem undefined_seed :
    observe "function f(){throw 1n} function go(){return [,,].reduce(f,undefined)===undefined}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem no_seed :
    observe "function f(){return 3n} function go(){return [,,].reduceRight(f)}" =
      .done (.error .typeError) := by kernel_rfl

theorem abrupt :
    observe "function f(x,k,a){a.seen=k;if(k===1)throw x;return 0n} function go(){let a=[3n,7n,1n];try{a.map(f)}catch(e){return e===7n && a.seen===1}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem inherits :
    observe "function id(x){return x} function go(){let a=[,];let p=Object.create(Object.getPrototypeOf(a));p[0]=2n;Object.setPrototypeOf(a,p);let r=a.map(id);return !Object.hasOwn(a,0) && Object.hasOwn(r,0) && r[0]===2n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem getter :
    observe "function g(){this[1]=4n;return 3n} function f(x){return x} function go(){let a=[,1n];Object.defineProperty(a,0,{get:g});let r=a.map(f);return r[0]===3n && r[1]===4n && a[1]===4n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem detached :
    observe "function id(x){return x} function go(){let map=[].map;return map(id)}" =
      .done (.error .typeError) := by kernel_rfl

theorem native_value :
    observe "function f(x,k,r){return this===undefined && r[k]===x} function go(){let o={map:[].map,length:1,0:7n};let a=o.map(f);return Array.isArray(a) && a[0] && o.map===[].map && o.map.length===1 && typeof o.map==='function'}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem getter_first :
    observe "function g(){throw 17n} function go(){let o={map:[].map};Object.defineProperty(o,'length',{get:g});try{o.map(null)}catch(e){return e===17n}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem bad_callback :
    observe "function go(){return [].map(0)}" =
      .done (.error .typeError) := by kernel_rfl

theorem array_tag :
    observe "function go(){let a=[];let p=Object.getPrototypeOf(a);let o=Object.create(p);Object.setPrototypeOf(a,null);return Array.isArray(p) && Array.isArray(a) && !Array.isArray(o)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem shadow :
    observe "function fake(x){return this.x===x} function go(){let Array={x:1n,isArray:fake};return Array.isArray(1n)}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem descriptor :
    observe "function go(){let a=[];Object.defineProperty(a,4,{value:3n});let d=Object.getOwnPropertyDescriptor(a,'length');return d.value===5 && !d.configurable && !d.enumerable && d.writable && a[4]===3n}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem lock_length :
    observe "function go(){let a=[1n];Object.defineProperty(a,'length',{writable:false});try{a[3]=4n}catch{return a.length===1 && !Object.hasOwn(a,3)}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem partial_shrink :
    observe "function go(){let a=[1n,2n,3n];Object.defineProperty(a,1,{configurable:false});try{Object.defineProperty(a,'length',{value:0,writable:false})}catch{return a.length===2 && !Object.hasOwn(a,2) && !Object.getOwnPropertyDescriptor(a,'length').writable}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem range :
    observe "function go(){let a=[];a.length=-1}" =
      .done (.error .rangeError) := by kernel_rfl

theorem from_callback :
    observe "function q(x){return 120n/x} function go(){return [2n,,0n].map(q)}" =
      .done (.error .rangeError) := by kernel_rfl

theorem custom_species :
    observe "function f(x){return x} function go(){let a=[1];a.constructor={};return a.map(f)}" =
      .blocked "custom array species" := by kernel_rfl

theorem unknown_member :
    observe "function go(){return [].push}" =
      .blocked "intrinsic property" := by kernel_rfl

theorem constructor_absent :
    observe "function f(x){return x} function go(){let a=[1];a.constructor=undefined;return Object.hasOwn(a,\"constructor\") && a.map(f)[0]===1}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem constructor_null :
    observe "function f(x){return x} function go(){let a=[1];a.constructor=null;return a.map(f)}" =
      .done (.error .typeError) := by kernel_rfl

theorem method_shadow :
    observe "function go(){let a=[];a.push=3;let o={};o.valueOf=4;return Object.hasOwn(a,\"push\") && a.push===3 && o.valueOf===4}" =
      .done (.ok (flag true)) := by kernel_rfl

theorem method_closed :
    observe "function go(){let a=[];Object.preventExtensions(a);a.push=3}" =
      .done (.error .typeError) := by kernel_rfl

theorem method_root :
    observe "function go(){let r=Object.getPrototypeOf({});r.push=3;return [].push}" =
      .blocked "intrinsic property" := by kernel_rfl

theorem constructor_accessor :
    observe "function g(){throw 3n} function f(){throw 7n} function go(){let a=[1];Object.defineProperty(a,'constructor',{get:g});try{a.map(f)}catch(e){return e===3n}return false}" =
      .done (.ok (flag true)) := by kernel_rfl

end JsProof.Flow.ArrayTests

#print axioms JsProof.Flow.ArrayTests.sparse
#print axioms JsProof.Flow.ArrayTests.filter_dense
#print axioms JsProof.Flow.ArrayTests.some_stops
#print axioms JsProof.Flow.ArrayTests.every_stops
#print axioms JsProof.Flow.ArrayTests.snapshot
#print axioms JsProof.Flow.ArrayTests.shrink
#print axioms JsProof.Flow.ArrayTests.find_holes
#print axioms JsProof.Flow.ArrayTests.reverse_find
#print axioms JsProof.Flow.ArrayTests.fold
#print axioms JsProof.Flow.ArrayTests.undefined_seed
#print axioms JsProof.Flow.ArrayTests.no_seed
#print axioms JsProof.Flow.ArrayTests.abrupt
#print axioms JsProof.Flow.ArrayTests.inherits
#print axioms JsProof.Flow.ArrayTests.getter
#print axioms JsProof.Flow.ArrayTests.detached
#print axioms JsProof.Flow.ArrayTests.native_value
#print axioms JsProof.Flow.ArrayTests.getter_first
#print axioms JsProof.Flow.ArrayTests.bad_callback
#print axioms JsProof.Flow.ArrayTests.array_tag
#print axioms JsProof.Flow.ArrayTests.shadow
#print axioms JsProof.Flow.ArrayTests.descriptor
#print axioms JsProof.Flow.ArrayTests.lock_length
#print axioms JsProof.Flow.ArrayTests.partial_shrink
#print axioms JsProof.Flow.ArrayTests.range
#print axioms JsProof.Flow.ArrayTests.from_callback
#print axioms JsProof.Flow.ArrayTests.custom_species
#print axioms JsProof.Flow.ArrayTests.unknown_member
#print axioms JsProof.Flow.ArrayTests.constructor_absent
#print axioms JsProof.Flow.ArrayTests.constructor_null
#print axioms JsProof.Flow.ArrayTests.method_shadow
#print axioms JsProof.Flow.ArrayTests.method_closed
#print axioms JsProof.Flow.ArrayTests.method_root
#print axioms JsProof.Flow.ArrayTests.constructor_accessor
