import Test262ArrayFlatProxy
import Test262Reflexivity

/-!
Independent forwarding, order, receiver and boundary controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayFlatProxy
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

open Compound.ArithmeticNumber (sum product)
open ArrayFlat (Term Reply Reads)
open ArrayFlatSpecies.Read (arrayTerm)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ArrayFlatProxy.lexAll
#print axioms JsProof.Test262.ArrayFlatProxy.parse
#print axioms JsProof.Test262.ArrayFlatProxy.verify
#print axioms JsProof.Test262.ArrayFlatProxy.separate
#print axioms JsProof.Test262.ArrayFlatProxy.installed
#print axioms JsProof.Test262.ArrayFlatProxy.transparent
#print axioms JsProof.Test262.ArrayFlatProxy.appended
#print axioms JsProof.Test262.ArrayFlatProxy.same_key
#print axioms JsProof.Test262.ArrayFlatProxy.get_forwarded
#print axioms JsProof.Test262.ArrayFlatProxy.has_forwarded
#print axioms JsProof.Test262.ArrayFlatProxy.get_invoked
#print axioms JsProof.Test262.ArrayFlatProxy.get_ok
#print axioms JsProof.Test262.ArrayFlatProxy.has_args
#print axioms JsProof.Test262.ArrayFlatProxy.has_rejects_extra
#print axioms JsProof.Test262.ArrayFlatProxy.has_settled
#print axioms JsProof.Test262.ArrayFlatProxy.has_ok
#print axioms JsProof.Test262.ArrayFlatProxy.live_has
#print axioms JsProof.Test262.ArrayFlatProxy.available
#print axioms JsProof.Test262.ArrayFlatProxy.prepared
#print axioms JsProof.Test262.ArrayFlatProxy.observed
#print axioms JsProof.Test262.ArrayFlatProxy.complete
#print axioms JsProof.Test262.ArrayFlatProxy.sound
#print axioms JsProof.Test262.ArrayFlatProxy.passBoth

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem nested : sample "const getCalls=[],hasCalls=[];const handler={get:function(t,p,r){getCalls.push(p);return Reflect.get(t,p,r);},has:function(t,p,r){hasCalls.push(p);return Reflect.has(t,p,r);}};\nconst tier2=new Proxy([9],handler);const tier1=new Proxy([tier2],handler);Array.prototype.flat.call(tier1,1);assert.compareArray(getCalls,['length','constructor','0','length','0']);assert.compareArray(hasCalls,['0','0']);" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlatProxy.nested

theorem identity_callback : sample "assert.sameValue(typeof Array.prototype.flatMap,\"function\");const getCalls=[],hasCalls=[];const handler={get:function(t,p,r){getCalls.push(p);return Reflect.get(t,p,r);},has:function(t,p,r){hasCalls.push(p);return Reflect.has(t,p,r);}}\nconst tier2=new Proxy([9],handler);const tier1=new Proxy([tier2],handler);Array.prototype.flatMap.call(tier1,function(a){return a;});assert.compareArray(getCalls,['length','constructor','0','length','0']);assert.compareArray(hasCalls,['0','0']);" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlatProxy.identity_callback

theorem stop_at_zero : sample "const getCalls=[],hasCalls=[];const handler={get:function(t,p,r){getCalls.push(p);return Reflect.get(t,p,r);},has:function(t,p,r){hasCalls.push(p);return Reflect.has(t,p,r);}};\nconst tier2=new Proxy([9],handler);const tier1=new Proxy([tier2],handler);Array.prototype.flat.call(tier1,0);assert.compareArray(getCalls,['length','constructor','0']);assert.compareArray(hasCalls,['0']);" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlatProxy.stop_at_zero

theorem reordered : sample "const getCalls=[],hasCalls=[];const handler={get:function(t,p,r){getCalls.push(p);return Reflect.get(t,p,r);},has:function(t,p,r){hasCalls.push(p);return Reflect.has(t,p,r);}};\nconst tier2=new Proxy([9],handler);const tier1=new Proxy([tier2],handler);Array.prototype.flat.call(tier1,0);assert.compareArray(getCalls,['constructor','length','0']);assert.compareArray(hasCalls,['0']);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlatProxy.reordered

theorem extra_call : sample "const getCalls=[],hasCalls=[];const handler={get:function(t,p,r){getCalls.push(p);return Reflect.get(t,p,r);},has:function(t,p,r){hasCalls.push(p);return Reflect.has(t,p,r);}};\nconst tier2=new Proxy([9],handler);const tier1=new Proxy([tier2],handler);Array.prototype.flat.call(tier1,1);assert.compareArray(getCalls,['length','constructor','0','length','constructor','0']);assert.compareArray(hasCalls,['0','0']);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlatProxy.extra_call

theorem wrong_receiver : sample "const getCalls=[],hasCalls=[];const handler={get:function(t,p,r){getCalls.push(p);return Reflect.get(t,p,t);},has:function(t,p,r){hasCalls.push(p);return Reflect.has(t,p,r);}};\nconst tier2=new Proxy([9],handler);const tier1=new Proxy([tier2],handler);Array.prototype.flat.call(tier1,1);assert.compareArray(getCalls,['length','constructor','0','length','0']);assert.compareArray(hasCalls,['0','0']);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlatProxy.wrong_receiver

theorem need_ASI : sample "assert.sameValue(typeof Array.prototype.flatMap,\"function\");const getCalls=[],hasCalls=[];const handler={get:function(t,p,r){getCalls.push(p);return Reflect.get(t,p,r);},has:function(t,p,r){hasCalls.push(p);return Reflect.has(t,p,r);}} const tier2=new Proxy([9],handler);const tier1=new Proxy([tier2],handler);Array.prototype.flatMap.call(tier1,function(a){return a;});assert.compareArray(getCalls,['length','constructor','0','length','0']);assert.compareArray(hasCalls,['0','0']);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayFlatProxy.need_ASI
end JsProof.Test262.ArrayFlatProxy
