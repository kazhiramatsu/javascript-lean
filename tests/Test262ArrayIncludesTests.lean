import Test262ArrayIncludes
import Test262Reflexivity

/-!
Independent calls with a nullish receiver, a read trap, and nested getters.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayIncludes
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal)
open IteratorCells.Read (binding value)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool eq3)
open ArrayPrepare.Read (small raises endRaises)
open ArraySearch (Method Request Query Trail Visits Searches)
open Proxies (Link)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ArrayIncludes.lexAll
#print axioms JsProof.Test262.ArrayIncludes.parse
#print axioms JsProof.Test262.ArrayIncludes.verify
#print axioms JsProof.Test262.ArrayIncludes.resolved
#print axioms JsProof.Test262.ArrayIncludes.call_iff
#print axioms JsProof.Test262.ArrayIncludes.Called.trace
#print axioms JsProof.Test262.ArrayIncludes.defined
#print axioms JsProof.Test262.ArrayIncludes.initialized
#print axioms JsProof.Test262.ArrayIncludes.ordinary
#print axioms JsProof.Test262.ArrayIncludes.installs_zero
#print axioms JsProof.Test262.ArrayIncludes.stores
#print axioms JsProof.Test262.ArrayIncludes.installed
#print axioms JsProof.Test262.ArrayIncludes.empty_log
#print axioms JsProof.Test262.ArrayIncludes.recorded
#print axioms JsProof.Test262.ArrayIncludes.dispatched
#print axioms JsProof.Test262.ArrayIncludes.read
#print axioms JsProof.Test262.ArrayIncludes.writes_visible
#print axioms JsProof.Test262.ArrayIncludes.compared
#print axioms JsProof.Test262.ArrayIncludes.logged_iff
#print axioms JsProof.Test262.ArrayIncludes.clean_iff
#print axioms JsProof.Test262.ArrayIncludes.nullish
#print axioms JsProof.Test262.ArrayIncludes.early_iff
#print axioms JsProof.Test262.ArrayIncludes.sequence_iff
#print axioms JsProof.Test262.ArrayIncludes.early_all
#print axioms JsProof.Test262.ArrayIncludes.run_iff
#print axioms JsProof.Test262.ArrayIncludes.verify_iff
#print axioms JsProof.Test262.ArrayIncludes.passBoth

def sample (s : String) (helper : Bool) :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify helper)
  | _ => false

theorem fails_early : sample "var includes=Array.prototype.includes;assert.throws(TypeError,function(){includes.call(null,1n);});" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayIncludes.fails_early

theorem nan_then_outside : sample "function getCleanObj(){var obj={};Object.defineProperty(obj,'length',{get:function(){Object.defineProperty(obj,'0',{get:function(){obj[1]=NaN;obj[3]=4n;return 'b';}});return 3;}});return obj;}var obj;obj=getCleanObj();assert.sameValue([].includes.call(obj,NaN),true);obj=getCleanObj();assert.sameValue([].includes.call(obj,4n),false,'outside');assert.sameValue(obj[3],4n);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayIncludes.nan_then_outside

theorem ordered : sample "var calls;var obj={};var p=new Proxy(obj,{get:function(_,key){calls.push(key);if(key==='length'){return 3;}return key * 5;}});calls=[];assert.sameValue([].includes.call(p,5),true);assert.compareArray(calls,['length','0','1']);" true = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayIncludes.ordered

theorem unequal : sample "function getCleanObj(){var obj={};Object.defineProperty(obj,'length',{get:function(){Object.defineProperty(obj,'0',{get:function(){obj[1]=NaN;obj[3]=4n;return 'b';}});return 3;}});return obj;}var obj;obj=getCleanObj();assert.sameValue([].includes.call(obj,NaN),true);obj=getCleanObj();assert.sameValue([].includes.call(obj,4n),true,'outside');assert.sameValue(obj[3],4n);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayIncludes.unequal

theorem extra_read : sample "var calls;var obj={};var p=new Proxy(obj,{get:function(_,key){calls.push(key);if(key==='length'){return 3;}return key * 5;}});calls=[];assert.sameValue([].includes.call(p,5),true);assert.compareArray(calls,['length','0','1','2']);" true = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayIncludes.extra_read

theorem missing_helper : sample "var calls;var obj={};var p=new Proxy(obj,{get:function(_,key){calls.push(key);if(key==='length'){return 3;}return key * 5;}});calls=[];assert.sameValue([].includes.call(p,5),true);assert.compareArray(calls,['length','0','1']);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayIncludes.missing_helper

theorem newline : sample "function getCleanObj(){var obj={};Object.defineProperty(obj,'length',{get:function(){Object.defineProperty(obj,'0',{get:function(){obj[1]=NaN;obj[3]=4n;return 'b';}});return\n3;}});return obj;}var obj;obj=getCleanObj();assert.sameValue([].includes.call(obj,NaN),true);obj=getCleanObj();assert.sameValue([].includes.call(obj,4n),false,'outside');assert.sameValue(obj[3],4n);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayIncludes.newline

theorem wrong_receiver : sample "var includes=Array.prototype.includes;assert.throws(TypeError,function(){includes.call(true,1n);});" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayIncludes.wrong_receiver

#print axioms JsProof.Objects.ArraySearch.Query.includes_read
#print axioms JsProof.Objects.ArraySearch.Visits.reads
#print axioms JsProof.Objects.ArraySearch.reads_iff
#print axioms JsProof.Objects.ArraySearch.without_has
end JsProof.Test262.ArrayIncludes
