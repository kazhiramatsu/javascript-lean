import Test262ArrayConcatProto
import Test262Reflexivity

/-!
Synthetic literal, ASI, prototype inheritance and cleanup controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatProto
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
open ArrayConcatItems (spread spreadKey symbolCtor methodKey Reads defineId)
open Defaults (Formal arity)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ArrayConcatProto.lexAll
#print axioms JsProof.Test262.ArrayConcatProto.parse
#print axioms JsProof.Test262.ArrayConcatProto.verify
#print axioms JsProof.Test262.ArrayConcatProto.fn_length
#print axioms JsProof.Test262.ArrayConcatProto.re_length
#print axioms JsProof.Test262.ArrayConcatProto.installed
#print axioms JsProof.Test262.ArrayConcatProto.resolved
#print axioms JsProof.Test262.ArrayConcatProto.updated
#print axioms JsProof.Test262.ArrayConcatProto.unchanged_size
#print axioms JsProof.Test262.ArrayConcatProto.wrote
#print axioms JsProof.Test262.ArrayConcatProto.erased
#print axioms JsProof.Test262.ArrayConcatProto.prepared
#print axioms JsProof.Test262.ArrayConcatProto.defaults
#print axioms JsProof.Test262.ArrayConcatProto.tested
#print axioms JsProof.Test262.ArrayConcatProto.effect
#print axioms JsProof.Test262.ArrayConcatProto.executed
#print axioms JsProof.Test262.ArrayConcatProto.each
#print axioms JsProof.Test262.ArrayConcatProto.witness
#print axioms JsProof.Test262.ArrayConcatProto.completed
#print axioms JsProof.Test262.ArrayConcatProto.sound
#print axioms JsProof.Test262.ArrayConcatProto.passBoth

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem functions : sample "var fn=function(a,b){}\nassert.compareArray([fn],[].concat(fn));fn[Symbol.isConcatSpreadable]=true;fn[0]=7,fn[1]=5;assert.compareArray([7,5],[].concat(fn));Function.prototype[Symbol.isConcatSpreadable]=true;Function.prototype[1]=4;assert.compareArray([void 0,4],[].concat(function(a,b){}));delete Function.prototype[1];delete Function.prototype[Symbol.isConcatSpreadable];" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatProto.functions

theorem patterns : sample "var re=/qz/;assert.compareArray([].concat(re),[re]);re[Symbol.isConcatSpreadable]=true;re[0]=6,re.length=1;assert.compareArray([].concat(re),[6]);RegExp.prototype[Symbol.isConcatSpreadable]=true;RegExp.prototype.length=2;RegExp.prototype[0]=7;assert.compareArray([].concat(/d/),[7,void 0]);delete RegExp.prototype[0];delete RegExp.prototype[Symbol.isConcatSpreadable];delete RegExp.prototype.length;" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatProto.patterns

theorem sameLine : sample "var fn=function(a,b){} assert.compareArray([fn],[].concat(fn));fn[Symbol.isConcatSpreadable]=true;fn[0]=7,fn[1]=5;assert.compareArray([7,5],[].concat(fn));Function.prototype[Symbol.isConcatSpreadable]=true;Function.prototype[1]=4;assert.compareArray([void 0,4],[].concat(function(a,b){}));delete Function.prototype[1];delete Function.prototype[Symbol.isConcatSpreadable];" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatProto.sameLine

theorem differentArity : sample "var fn=function(a,b){}\nassert.compareArray([fn],[].concat(fn));fn[Symbol.isConcatSpreadable]=true;fn[0]=7,fn[1]=5;assert.compareArray([7,5],[].concat(fn));Function.prototype[Symbol.isConcatSpreadable]=true;Function.prototype[1]=4;assert.compareArray([void 0,4],[].concat(function(a){}));delete Function.prototype[1];delete Function.prototype[Symbol.isConcatSpreadable];" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatProto.differentArity

theorem leaked : sample "var re=/qz/;assert.compareArray([].concat(re),[re]);re[Symbol.isConcatSpreadable]=true;re[0]=6,re.length=1;assert.compareArray([].concat(re),[6]);RegExp.prototype[Symbol.isConcatSpreadable]=true;RegExp.prototype.length=2;RegExp.prototype[0]=7;assert.compareArray([].concat(/d/),[7,void 0]);delete RegExp.prototype[0];delete RegExp.prototype[Symbol.isConcatSpreadable];" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatProto.leaked

theorem missingOwn : sample "var re=/qz/;assert.compareArray([].concat(re),[re]);re[Symbol.isConcatSpreadable]=true;re[0]=6,re.length=2;assert.compareArray([].concat(re),[6]);RegExp.prototype[Symbol.isConcatSpreadable]=true;RegExp.prototype.length=2;RegExp.prototype[0]=7;assert.compareArray([].concat(/d/),[7,void 0]);delete RegExp.prototype[0];delete RegExp.prototype[Symbol.isConcatSpreadable];delete RegExp.prototype.length;" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatProto.missingOwn

theorem patternGap : sample "var re=/qz /;assert.compareArray([].concat(re),[re]);re[Symbol.isConcatSpreadable]=true;re[0]=6,re.length=1;assert.compareArray([].concat(re),[6]);RegExp.prototype[Symbol.isConcatSpreadable]=true;RegExp.prototype.length=2;RegExp.prototype[0]=7;assert.compareArray([].concat(/d/),[7,void 0]);delete RegExp.prototype[0];delete RegExp.prototype[Symbol.isConcatSpreadable];delete RegExp.prototype.length;" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatProto.patternGap

theorem flagged : sample "var re=/qz/g;assert.compareArray([].concat(re),[re]);re[Symbol.isConcatSpreadable]=true;re[0]=6,re.length=1;assert.compareArray([].concat(re),[6]);RegExp.prototype[Symbol.isConcatSpreadable]=true;RegExp.prototype.length=2;RegExp.prototype[0]=7;assert.compareArray([].concat(/d/),[7,void 0]);delete RegExp.prototype[0];delete RegExp.prototype[Symbol.isConcatSpreadable];delete RegExp.prototype.length;" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatProto.flagged

theorem badIdentity : sample "var re=/qz/;assert.compareArray([].concat(/qz/),[re]);re[Symbol.isConcatSpreadable]=true;re[0]=6,re.length=1;assert.compareArray([].concat(re),[6]);RegExp.prototype[Symbol.isConcatSpreadable]=true;RegExp.prototype.length=2;RegExp.prototype[0]=7;assert.compareArray([].concat(/d/),[7,void 0]);delete RegExp.prototype[0];delete RegExp.prototype[Symbol.isConcatSpreadable];delete RegExp.prototype.length;" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatProto.badIdentity

theorem wrongProto : sample "var fn=function(a,b){}\nassert.compareArray([fn],[].concat(fn));fn[Symbol.isConcatSpreadable]=true;fn[0]=7,fn[1]=5;assert.compareArray([7,5],[].concat(fn));Function.prototype[Symbol.isConcatSpreadable]=true;RegExp.prototype[1]=4;assert.compareArray([void 0,4],[].concat(function(a,b){}));delete Function.prototype[1];delete Function.prototype[Symbol.isConcatSpreadable];" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayConcatProto.wrongProto
end JsProof.Test262.ArrayConcatProto
