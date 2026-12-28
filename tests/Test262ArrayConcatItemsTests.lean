import Test262ArrayConcatItems
import Test262Reflexivity

/-!
Synthetic mapped, unmapped, strict directive, getter and mode controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatItems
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
open Arguments.Selection (duplicate linked)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Arguments.Selection.later_iff
#print axioms JsProof.Objects.Arguments.Selection.later_false
#print axioms JsProof.Objects.Arguments.Selection.unique
#print axioms JsProof.Objects.Arguments.Selection.selected
#print axioms JsProof.Objects.Arguments.Selection.strict
#print axioms JsProof.Objects.Arguments.Selection.duplicate_last
#print axioms JsProof.Objects.Arguments.Selection.initial
#print axioms JsProof.Test262.ArrayConcatItems.lexAll
#print axioms JsProof.Test262.ArrayConcatItems.parse
#print axioms JsProof.Test262.ArrayConcatItems.verify
#print axioms JsProof.Test262.ArrayConcatItems.admitted
#print axioms JsProof.Test262.ArrayConcatItems.installed
#print axioms JsProof.Test262.ArrayConcatItems.species_first
#print axioms JsProof.Test262.ArrayConcatItems.spreadable
#print axioms JsProof.Test262.ArrayConcatItems.synchronized
#print axioms JsProof.Test262.ArrayConcatItems.activation
#print axioms JsProof.Test262.ArrayConcatItems.applied
#print axioms JsProof.Test262.ArrayConcatItems.edited
#print axioms JsProof.Test262.ArrayConcatItems.started
#print axioms JsProof.Test262.ArrayConcatItems.detached
#print axioms JsProof.Test262.ArrayConcatItems.compared
#print axioms JsProof.Test262.ArrayConcatItems.result
#print axioms JsProof.Test262.ArrayConcatItems.finish_safe
#print axioms JsProof.Test262.ArrayConcatItems.no_later_read
#print axioms JsProof.Test262.ArrayConcatItems.raised
#print axioms JsProof.Test262.ArrayConcatItems.observed
#print axioms JsProof.Test262.ArrayConcatItems.completed
#print axioms JsProof.Test262.ArrayConcatItems.sound
#print axioms JsProof.Test262.ArrayConcatItems.passBoth
#print axioms JsProof.Test262.ArrayConcatItems.passOne

def sample (profile : Profile) (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify profile)
  | _ => false

theorem extended : sample .compare "var args=(function(a,b){return arguments;})(9,7);args[Symbol.isConcatSpreadable]=true;assert.compareArray([].concat(args,args),[9,7,9,7]);Object.defineProperty(args,\"length\",{value:3});assert.compareArray([].concat(args),[9,7,void 0]);" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatItems.extended

theorem explicitStrict : sample .compare "var args=(function(a,b){\"use strict\";return arguments;})(9,7);args[Symbol.isConcatSpreadable]=true;assert.compareArray([].concat(args,args),[9,7,9,7]);Object.defineProperty(args,\"length\",{value:3});assert.compareArray([].concat(args),[9,7,void 0]);" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatItems.explicitStrict

theorem shortened : sample .compare "var args=(function(a,b){return arguments;})(9,7);args[Symbol.isConcatSpreadable]=true;assert.compareArray([].concat(args,args),[9,7,9,7]);Object.defineProperty(args,\"length\",{value:1});assert.compareArray([].concat(args),[9]);" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatItems.shortened

theorem detachedSlot : sample .compare "var args=(function(a,b){return arguments;})(9,7);delete args[0];args[Symbol.isConcatSpreadable]=true;assert.compareArray([void 0,7],[].concat(args));" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatItems.detachedSlot

theorem throwsFirst : sample .direct "var args=(function(a,b){return arguments;})(9,7);Object.defineProperty(args,0,{get:function(){throw new Test262Error();}});args[Symbol.isConcatSpreadable]=true;assert.throws(Test262Error,function(){return [].concat(args,args);});" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatItems.throwsFirst

theorem lastFormal : sample .sloppy "var args=(function(a,a){return arguments;})(9,7);args[Symbol.isConcatSpreadable]=true;assert.compareArray([].concat(args,args),[9,7,9,7]);Object.defineProperty(args,\"length\",{value:3});assert.compareArray([].concat(args),[9,7,void 0]);" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatItems.lastFormal

theorem wrongMode : sample .compare "var args=(function(a,a){return arguments;})(9,7);args[Symbol.isConcatSpreadable]=true;assert.compareArray([].concat(args,args),[9,7,9,7]);Object.defineProperty(args,\"length\",{value:3});assert.compareArray([].concat(args),[9,7,void 0]);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatItems.wrongMode

theorem earlyError : sample .sloppy "var args=(function(a,a){\"use strict\";return arguments;})(9,7);args[Symbol.isConcatSpreadable]=true;assert.compareArray([].concat(args,args),[9,7,9,7]);Object.defineProperty(args,\"length\",{value:3});assert.compareArray([].concat(args),[9,7,void 0]);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatItems.earlyError

theorem escaped : sample .compare "var args=(function(a,b){\"use\\x20strict\";return arguments;})(9,7);args[Symbol.isConcatSpreadable]=true;assert.compareArray([].concat(args,args),[9,7,9,7]);Object.defineProperty(args,\"length\",{value:3});assert.compareArray([].concat(args),[9,7,void 0]);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatItems.escaped

theorem missingReturn : sample .compare "var args=(function(a,b){return\n arguments;})(9,7);args[Symbol.isConcatSpreadable]=true;assert.compareArray([].concat(args,args),[9,7,9,7]);Object.defineProperty(args,\"length\",{value:3});assert.compareArray([].concat(args),[9,7,void 0]);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatItems.missingReturn

theorem wrongElement : sample .compare "var args=(function(a,b){return arguments;})(9,7);delete args[0];args[Symbol.isConcatSpreadable]=true;assert.compareArray([9,7],[].concat(args));" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatItems.wrongElement

theorem noThrow : sample .direct "var args=(function(a,b){return arguments;})(9,7);Object.defineProperty(args,4,{get:function(){throw new Test262Error();}});args[Symbol.isConcatSpreadable]=true;assert.throws(Test262Error,function(){return [].concat(args,args);});" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatItems.noThrow
end JsProof.Test262.ArrayConcatItems
