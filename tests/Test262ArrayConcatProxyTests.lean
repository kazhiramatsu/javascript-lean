import Test262ArrayConcatProxy
import Test262Reflexivity

/-!
Synthetic revocation, nested forwarding, maximum length and source controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatProxy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorCells.Id (objectCtor)
open Assignments (ascii)
open ArrayEdge.Read (throwing)
open IteratorMutate (setValue assigned)
open ArrayConcatItems (spread spreadKey symbolCtor methodKey Reads)
open Proxies (Link)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Proxies.Chain.transparent
#print axioms JsProof.Objects.Proxies.Chain.revoked
#print axioms JsProof.Objects.Proxies.Chain.forwarded
#print axioms JsProof.Objects.Proxies.Chain.nested
#print axioms JsProof.Objects.Proxies.Chain.trapped
#print axioms JsProof.Objects.Proxies.Chain.checked
#print axioms JsProof.Test262.ArrayConcatProxy.lexAll
#print axioms JsProof.Test262.ArrayConcatProxy.parse
#print axioms JsProof.Test262.ArrayConcatProxy.verify
#print axioms JsProof.Test262.ArrayConcatProxy.installed
#print axioms JsProof.Test262.ArrayConcatProxy.off_after
#print axioms JsProof.Test262.ArrayConcatProxy.once
#print axioms JsProof.Test262.ArrayConcatProxy.revoked
#print axioms JsProof.Test262.ArrayConcatProxy.global_read
#print axioms JsProof.Test262.ArrayConcatProxy.entry_created
#print axioms JsProof.Test262.ArrayConcatProxy.revoked_link
#print axioms JsProof.Test262.ArrayConcatProxy.revoke_then_get
#print axioms JsProof.Test262.ArrayConcatProxy.call_effect
#print axioms JsProof.Test262.ArrayConcatProxy.length_only
#print axioms JsProof.Test262.ArrayConcatProxy.before_lookup
#print axioms JsProof.Test262.ArrayConcatProxy.after_lookup
#print axioms JsProof.Test262.ArrayConcatProxy.overflow_before_indices
#print axioms JsProof.Test262.ArrayConcatProxy.unchanged
#print axioms JsProof.Test262.ArrayConcatProxy.revoked_inside
#print axioms JsProof.Test262.ArrayConcatProxy.evaluated
#print axioms JsProof.Test262.ArrayConcatProxy.expected_result
#print axioms JsProof.Test262.ArrayConcatProxy.observed
#print axioms JsProof.Test262.ArrayConcatProxy.wrote
#print axioms JsProof.Test262.ArrayConcatProxy.effect
#print axioms JsProof.Test262.ArrayConcatProxy.ran
#print axioms JsProof.Test262.ArrayConcatProxy.each
#print axioms JsProof.Test262.ArrayConcatProxy.witness
#print axioms JsProof.Test262.ArrayConcatProxy.sound
#print axioms JsProof.Test262.ArrayConcatProxy.passBoth

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem nested : sample "var p=new Proxy([],{});var q=new Proxy(p,{});assert.sameValue([9,8].concat(q).length,2);" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatProxy.nested

theorem revokedInside : sample "var a=[];var h=Proxy.revocable(a,{get:function(_,key){if(key===Symbol.isConcatSpreadable){h.revoke();}return a[key];}});assert.throws(TypeError,function(){[4].concat(h.proxy);});" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatProxy.revokedInside

theorem largeTrap : sample "var p=new Proxy([],{get:function(_target,key){if(key===\"length\"){return Number.MAX_SAFE_INTEGER;}},});assert.throws(TypeError,function(){[].concat(7,p);});" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatProxy.largeTrap

theorem largeData : sample "var b={};b.length=Number.MAX_SAFE_INTEGER;b[Symbol.isConcatSpreadable]=true;assert.throws(TypeError,function(){[4,5].concat(b);});" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatProxy.largeData

theorem doubleRevoke : sample "var h=Proxy.revocable([],{});h.revoke();h.revoke();assert.throws(TypeError,function(){[9].concat(h.proxy);});" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatProxy.doubleRevoke

theorem missingSize : sample "var c={};c[Symbol.isConcatSpreadable]=true;var r=new Proxy(c,{});assert.sameValue([].concat(r).length,0);" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatProxy.missingSize

theorem smallTotal : sample "var p=new Proxy([],{});var q=new Proxy(p,{});assert.sameValue([9,8].concat(q).length,3);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatProxy.smallTotal

theorem wrongEntity : sample "var a=[];var h=Proxy.revocable(a,{get:function(_,key){if(key===Symbol.isConcatSpreadable){h.revoke();}return h[key];}});assert.throws(TypeError,function(){[4].concat(h.proxy);});" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatProxy.wrongEntity

theorem asi : sample "var p=new Proxy([],{get:function(_target,key){if(key===\"length\"){return\nNumber.MAX_SAFE_INTEGER;}},});assert.throws(TypeError,function(){[].concat(7,p);});" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatProxy.asi

theorem noMark : sample "var b={};b.length=Number.MAX_SAFE_INTEGER;assert.throws(TypeError,function(){[4,5].concat(b);});" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatProxy.noMark

theorem live : sample "var h=Proxy.revocable([],{});assert.throws(TypeError,function(){[9].concat(h.proxy);});" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatProxy.live

theorem noChecks : sample "var a=[];" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatProxy.noChecks

theorem duplicateName : sample "var p=new Proxy([],{});var p=new Proxy(p,{});assert.sameValue([9,8].concat(q).length,2);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatProxy.duplicateName

theorem budget : sample "var p=new Proxy([],{get:function(_target,key){if(key===\"length\"){return Number.MAX_SAFE_INTEGER;}},});assert.throws(TypeError,function(){[].concat(p);});" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatProxy.budget
end JsProof.Test262.ArrayConcatProxy
