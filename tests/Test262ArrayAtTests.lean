import Test262ArrayAt
import Test262Reflexivity

/-!
Independent relative position controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayAt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take text number Reader)
open IteratorCells (State Memory plain literal)
open IteratorCells.Read (array value)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned)
open ArrayPrepare.Read (small endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId)
open Assignments (ascii)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ArrayAt.lexAll
#print axioms JsProof.Test262.ArrayAt.parse
#print axioms JsProof.Test262.ArrayAt.verify
#print axioms JsProof.Test262.ArrayAt.created
#print axioms JsProof.Test262.ArrayAt.via_coercion
#print axioms JsProof.Test262.ArrayAt.effect_call
#print axioms JsProof.Test262.ArrayAt.converted_once
#print axioms JsProof.Test262.ArrayAt.function_numeric
#print axioms JsProof.Test262.ArrayAt.annex_numeric
#print axioms JsProof.Test262.ArrayAt.representative
#print axioms JsProof.Test262.ArrayAt.fresh_symbol
#print axioms JsProof.Test262.ArrayAt.one_iff
#print axioms JsProof.Test262.ArrayAt.early_iff
#print axioms JsProof.Test262.ArrayAt.all_early
#print axioms JsProof.Test262.ArrayAt.run_iff
#print axioms JsProof.Test262.ArrayAt.verify_iff
#print axioms JsProof.Test262.ArrayAt.passBoth

def sample (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem negativeAndHoles : sample "assert.sameValue(typeof Array.prototype.at, \"function\");let a=[4,,9];assert.sameValue(a.at(-1),9);assert.sameValue(a.at(1),undefined);assert.sameValue(a.at(-4),undefined);" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayAt.negativeAndHoles

theorem effects : sample "assert.sameValue(typeof Array.prototype.at, \"function\");let valueOfCallCount=2;let index={valueOf(){valueOfCallCount++;return -1;}};let a=[4,,9];assert.sameValue(a.at(index),9);assert.sameValue(a.at(index),9);assert.sameValue(valueOfCallCount,4);" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayAt.effects

theorem noneConverts : sample "assert.sameValue(typeof Array.prototype.at, \"function\");let valueOfCallCount=2;let index={valueOf(){valueOfCallCount++;return -1;}};let a=[];assert.sameValue(a.at(index),undefined);assert.sameValue(valueOfCallCount,3);" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayAt.noneConverts

theorem ordinary : sample "assert.sameValue(typeof Array.prototype.at, \"function\");let a=[4,,9];assert.sameValue(a.at([]),4);assert.sameValue(a.at(function(){}),4);assert.sameValue(a.at(\"2\"),9);assert.sameValue(a.at(false),4);" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayAt.ordinary

theorem failing : sample "assert.sameValue(typeof Array.prototype.at, \"function\");let a=[4,,9];assert.throws(TypeError,()=>{a.at(Symbol());});assert.throws(TypeError,()=>{a.at(2n);});" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayAt.failing

theorem nullInput : sample "assert.sameValue(typeof Array.prototype.at, \"function\");assert.throws(TypeError,()=>{Array.prototype.at.call(null);});" = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayAt.nullInput

theorem observable : sample "assert.sameValue(typeof Array.prototype.at, \"function\");let valueOfCallCount=2;let index={valueOf(){valueOfCallCount++;return -1;}};let a=[4,,9];assert.sameValue(a.at(index),9);assert.sameValue(valueOfCallCount,2);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayAt.observable

theorem wrongSign : sample "assert.sameValue(typeof Array.prototype.at, \"function\");let a=[4,,9];assert.sameValue(a.at(-1),4);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayAt.wrongSign

theorem splitReturn : sample "assert.sameValue(typeof Array.prototype.at, \"function\");let valueOfCallCount=2;let index={valueOf(){valueOfCallCount++;return\n-1;}};let a=[4,,9];assert.sameValue(a.at(index),9);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayAt.splitReturn

theorem noUnbound : sample "assert.sameValue(typeof Array.prototype.at, \"function\");let a=[4,,9];assert.sameValue(a.at(index),9);" = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayAt.noUnbound

#print axioms JsProof.Objects.ArrayRange.At.lookup_iff
#print axioms JsProof.Objects.ArrayRange.At.run_iff
#print axioms JsProof.Objects.ArrayRange.At.converted
#print axioms JsProof.Objects.ArrayRange.At.empty_converts
#print axioms JsProof.Objects.ArrayRange.At.invoke_eq
#print axioms JsProof.Objects.ArrayRange.At.executes
end JsProof.Test262.ArrayAt
