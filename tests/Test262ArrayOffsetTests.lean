import Test262ArrayOffset
import Test262Reflexivity

/-!
Length and offset conversions with explicit receiver controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayOffset
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal)
open IteratorCells.Read (binding value elements)
open IteratorCells.Id (root source control expected arrayProto arrayCtor repeated global)
open Assign (lengthKey indexKey)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayThis.Read (bool returned)
open ArrayPrepare (functionProto callId)
open ArrayPrepare.Read (small functionBody assertTrue)
open IteratorMutate (setValue assigned)
open ArraySearch (Method Request)
open ArraySearch.Gap (Replayed Accounted)
open ArrayHost (methodName)
open ArrayZero (Width arrayText joinId intrinsic ownNumber ownText inheritedNumber)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ArrayOffset.lexAll
#print axioms JsProof.Test262.ArrayOffset.parse
#print axioms JsProof.Test262.ArrayOffset.verify
#print axioms JsProof.Test262.ArrayOffset.table_length
#print axioms JsProof.Test262.ArrayOffset.pattern_object
#print axioms JsProof.Test262.ArrayOffset.direct_literal
#print axioms JsProof.Test262.ArrayOffset.distinct_receiver
#print axioms JsProof.Test262.ArrayOffset.length_literal
#print axioms JsProof.Test262.ArrayOffset.Size.plain
#print axioms JsProof.Test262.ArrayOffset.via_number
#print axioms JsProof.Test262.ArrayOffset.before_indices
#print axioms JsProof.Test262.ArrayOffset.first_write
#print axioms JsProof.Test262.ArrayOffset.second_write
#print axioms JsProof.Test262.ArrayOffset.intermediate
#print axioms JsProof.Test262.ArrayOffset.ordered
#print axioms JsProof.Test262.ArrayOffset.captured
#print axioms JsProof.Test262.ArrayOffset.saved_read
#print axioms JsProof.Test262.ArrayOffset.execute_iff
#print axioms JsProof.Test262.ArrayOffset.measured_search
#print axioms JsProof.Test262.ArrayOffset.empty_created
#print axioms JsProof.Test262.ArrayOffset.empty_join
#print axioms JsProof.Test262.ArrayOffset.empty_search
#print axioms JsProof.Test262.ArrayOffset.sequence_iff
#print axioms JsProof.Test262.ArrayOffset.run_iff
#print axioms JsProof.Test262.ArrayOffset.flags_read
#print axioms JsProof.Test262.ArrayOffset.verify_iff
#print axioms JsProof.Test262.ArrayOffset.passBoth

def sample (s : String) (helper : Bool) :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify helper)
  | _ => false

theorem zero_array : sample "var i=Array.prototype.indexOf.call({length:[]},undefined);assert.sameValue(i,-1);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayOffset.zero_array

theorem hex_length : sample "var obj={31:'in',32:0x0020,length:'0x0020'};assert.sameValue(Array.prototype.lastIndexOf.call(obj,'in'),31);assert.sameValue(Array.prototype.indexOf.call(obj,32),-1);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayOffset.hex_length

theorem saved_child : sample "foo.prototype=new Array(4,5);function foo(){}var f=new foo();var o={toString:function(){return '7';}};f.length=o;var i=Array.prototype.lastIndexOf.call({length:{toString:function(){return '2';}}},undefined);assert.sameValue(i,-1);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayOffset.saved_child

theorem saved_number : sample "foo.prototype=new Array(3,4);function foo(){}var f=new foo();f.length=2;var i=Array.prototype.lastIndexOf.call({length:1},3);assert.sameValue(i,-1);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayOffset.saved_number

theorem global_alias : sample "var targetObj=this;var obj={1:targetObj,3:3,length:{toString:function(){return '3';}}};assert.sameValue(Array.prototype.indexOf.call(obj,targetObj),1);assert.sameValue(Array.prototype.indexOf.call(obj,3),-1);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayOffset.global_alias

theorem marked_order : sample "var toStringAccessed=false;var valueOfAccessed=false;var targetObj=this;var obj={4:targetObj,length:{toString:function(){toStringAccessed=true;return '5';},valueOf:function(){valueOfAccessed=true;return {};}}};assert.sameValue(Array.prototype.indexOf.call(obj,targetObj),4);assert(toStringAccessed);assert(valueOfAccessed);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayOffset.marked_order

theorem relative_offset : sample "var fromIndex={toString:function(){return '-2';}};var targetObj=new RegExp();assert.sameValue([targetObj,0,targetObj].lastIndexOf(targetObj,fromIndex),0);assert.sameValue([targetObj,0,targetObj].indexOf(targetObj,fromIndex),2);" false = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayOffset.relative_offset

theorem wrong_answer : sample "foo.prototype=new Array(4,5);function foo(){}var f=new foo();var o={toString:function(){return '7';}};f.length=o;var i=Array.prototype.lastIndexOf.call({length:{toString:function(){return '2';}}},undefined);assert.sameValue(i,0);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayOffset.wrong_answer

theorem reject_unwritten : sample "var toStringAccessed=false;var valueOfAccessed=false;var targetObj=this;var obj={4:targetObj,length:{toString:function(){toStringAccessed=true;return '5';},valueOf:function(){valueOfAccessed=false;return {};}}};assert.sameValue(Array.prototype.indexOf.call(obj,targetObj),4);assert(toStringAccessed);assert(valueOfAccessed);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayOffset.reject_unwritten

theorem reject_linebreak : sample "var toStringAccessed=false;var valueOfAccessed=false;var targetObj=this;var obj={4:targetObj,length:{toString:function(){toStringAccessed=true;return '5';},valueOf:function(){valueOfAccessed=true;return\n{};}}};assert.sameValue(Array.prototype.indexOf.call(obj,targetObj),4);assert(toStringAccessed);assert(valueOfAccessed);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayOffset.reject_linebreak

theorem reject_unbound : sample "var obj={0:targetObj,length:1};assert.sameValue(Array.prototype.indexOf.call(obj,targetObj),0);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayOffset.reject_unbound

theorem reject_wrong_offset : sample "var fromIndex={toString:function(){return '-2';}};var targetObj=new RegExp();assert.sameValue([targetObj,0,targetObj].lastIndexOf(targetObj,fromIndex),2);assert.sameValue([targetObj,0,targetObj].indexOf(targetObj,fromIndex),2);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayOffset.reject_wrong_offset

theorem reject_reassigned_proto : sample "foo.symbol=new Array(4,5);function foo(){}var f=new foo();var o={toString:function(){return '7';}};f.length=o;var i=Array.prototype.lastIndexOf.call({length:{toString:function(){return '2';}}},undefined);assert.sameValue(i,-1);" false = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayOffset.reject_reassigned_proto

#print axioms JsProof.Objects.ArraySearch.started_iff
#print axioms JsProof.Objects.ArraySearch.measured_iff
#print axioms JsProof.Objects.ArraySearch.measured_length
end JsProof.Test262.ArrayOffset
