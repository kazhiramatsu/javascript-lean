import Test262ArrayRangeAbrupt
import Test262Reflexivity

/-!
Independent abrupt operations and order controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayRangeAbrupt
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
open IteratorMutate (setValue assigned)
open Assignments (ascii)

open ArrayCopy (boolProto)
open ArrayAt.Read (series)
open IteratorCells.Id (numberProto stringProto)

open Properties (Fields)
open ArrayThis.Read (eq3)
open ArrayEdge.Read (throwing)
open Proxies

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ArrayRangeAbrupt.lexAll
#print axioms JsProof.Test262.ArrayRangeAbrupt.parse
#print axioms JsProof.Test262.ArrayRangeAbrupt.verify
#print axioms JsProof.Test262.ArrayRangeAbrupt.installed
#print axioms JsProof.Test262.ArrayRangeAbrupt.prepared
#print axioms JsProof.Test262.ArrayRangeAbrupt.forwarded
#print axioms JsProof.Test262.ArrayRangeAbrupt.received
#print axioms JsProof.Test262.ArrayRangeAbrupt.throw_has
#print axioms JsProof.Test262.ArrayRangeAbrupt.throw_delete
#print axioms JsProof.Test262.ArrayRangeAbrupt.put_iff
#print axioms JsProof.Test262.ArrayRangeAbrupt.delete_iff
#print axioms JsProof.Test262.ArrayRangeAbrupt.has_iff
#print axioms JsProof.Test262.ArrayRangeAbrupt.denied
#print axioms JsProof.Test262.ArrayRangeAbrupt.raised
#print axioms JsProof.Test262.ArrayRangeAbrupt.ran
#print axioms JsProof.Test262.ArrayRangeAbrupt.executed
#print axioms JsProof.Test262.ArrayRangeAbrupt.linked
#print axioms JsProof.Test262.ArrayRangeAbrupt.observed
#print axioms JsProof.Test262.ArrayRangeAbrupt.completed
#print axioms JsProof.Test262.ArrayRangeAbrupt.no_actions
#print axioms JsProof.Test262.ArrayRangeAbrupt.stopped
#print axioms JsProof.Test262.ArrayRangeAbrupt.prepend_failed
#print axioms JsProof.Test262.ArrayRangeAbrupt.sound
#print axioms JsProof.Test262.ArrayRangeAbrupt.passBoth

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem denied_copy : sample "var o={length:6}; Object.defineProperty(o,\"5\",{configurable:false,writable:true});assert.throws(TypeError,function(){Array.prototype.copyWithin.call(o,5,1);});" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayRangeAbrupt.denied_copy

theorem trapping_delete : sample "var o={'6':'x',length:7};var p=new Proxy(o,{deleteProperty:function(t,prop){if(prop==='6'){throw new Test262Error();}}});assert.throws(Test262Error,function(){Array.prototype.copyWithin.call(p,6,2);});" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayRangeAbrupt.trapping_delete

theorem trapping_has : sample "var o={'1':99,length:3};var p=new Proxy(o,{has:function(){throw new Test262Error();}}); assert.throws(Test262Error,function(){Array.prototype.copyWithin.call(p,1,2);});" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayRangeAbrupt.trapping_has

theorem skipped_then_thrown : sample "var a1=[];Object.freeze(a1);a1.fill(8);var a2={length:1};Object.defineProperty(a2,'0',{set:function(){throw new Test262Error();}})\nassert.throws(Test262Error,function() {Array.prototype.fill.call(a2);});" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayRangeAbrupt.skipped_then_thrown

theorem getter_only : sample "assert.throws(TypeError,function(){Array.prototype.unshift.call({get 0(){}},9)},\"blocked\")" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayRangeAbrupt.getter_only

theorem noop : sample "let a=[false];Object.freeze(a);a.reverse();" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayRangeAbrupt.noop

theorem bad_branch : sample "var o={length:6}; Object.defineProperty(o,\"5\",{configurable:false,writable:true});assert.throws(TypeError,function(){Array.prototype.copyWithin.call(o,5,6);});" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayRangeAbrupt.bad_branch

theorem wrong_assumption : sample "var o={'6':'x',length:7};var p=new Proxy(o,{deleteProperty:function(t,prop){if(prop==='2'){throw new Test262Error();}}});assert.throws(Test262Error,function(){Array.prototype.copyWithin.call(p,6,2);});" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayRangeAbrupt.wrong_assumption

theorem wrong_trap_type : sample "var o={'1':99,length:3};var p=new Proxy(o,{has:function(){throw new Test262Error();}}); assert.throws(TypeError,function(){Array.prototype.copyWithin.call(p,1,2);});" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayRangeAbrupt.wrong_trap_type

theorem asi_forbidden : sample "var a1=[];Object.freeze(a1);a1.fill(8);var a2={length:1};Object.defineProperty(a2,'0',{set:function(){throw new Test262Error();}}) assert.throws(Test262Error,function() {Array.prototype.fill.call(a2);});" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayRangeAbrupt.asi_forbidden

#print axioms JsProof.Objects.Proxies.Removal.finish_iff
#print axioms JsProof.Objects.Proxies.Removal.choose_iff
#print axioms JsProof.Objects.Proxies.Removal.run_iff
#print axioms JsProof.Objects.Proxies.Removal.revoked
#print axioms JsProof.Objects.Proxies.Removal.forwarding
#print axioms JsProof.Objects.Proxies.Removal.trapped
#print axioms JsProof.Objects.Proxies.Removal.abrupt
#print axioms JsProof.Objects.Proxies.Removal.normal
#print axioms JsProof.Objects.Proxies.Removal.declined
#print axioms JsProof.Objects.Proxies.Removal.absent
#print axioms JsProof.Objects.Proxies.Removal.retained
#print axioms JsProof.Objects.Proxies.Removal.invariant
end JsProof.Test262.ArrayRangeAbrupt
