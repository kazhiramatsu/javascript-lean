import Test262AsyncRelationBrand
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AsyncRelationBrand.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p

def sample :=
  "class C{#field;static async isNameIn(value){return #field in await(value);}}" ++
  "C.isNameIn({}).then(function(result){assert.sameValue(result,false);return C.isNameIn(new C());})" ++
  ".then(function(result){assert.sameValue(result,true);}).then($DONE,$DONE);"

theorem reverseOrder : test sample = true := by kernel_rfl
theorem budgetShort : (launch ⟨false,true,false,true⟩ >>= fun w =>
    (engine ⟨false,true,false,true⟩).run w 6) = none := by kernel_rfl

theorem denied : test (sample ++ "1;") = false := by kernel_rfl
theorem firstError : observe ⟨true,true,false,true⟩ 4 =
    some ([true],[.rejected (.testError 2)],[]) := by kernel_rfl
theorem secondError : observe ⟨false,true,false,false⟩ 7 =
    some ([false,true],[.rejected (.testError 3)],[]) := by kernel_rfl
theorem splitAsync : test "class C{#field;static async\nisNameIn(value){return #field in await(value);}}C.isNameIn({}).then(function(result){assert.sameValue(result,false);return C.isNameIn(new C());}).then(function(result){assert.sameValue(result,true);}).then($DONE,$DONE);" = false :=
  by kernel_rfl
theorem splitReturn : test "class C{#field;static async isNameIn(value){return #field in await(value);}}C.isNameIn({}).then(function(result){assert.sameValue(result,false);return\nC.isNameIn(new C());}).then(function(result){assert.sameValue(result,true);}).then($DONE,$DONE);" = false :=
  by kernel_rfl
theorem noCompletion : test "class C{#field;static async isNameIn(value){return #field in await(value);}}C.isNameIn({}).then(function(result){assert.sameValue(result,false);return C.isNameIn(new C());}).then(function(result){assert.sameValue(result,true);});" = false :=
  by kernel_rfl

end JsProof.Test262.AsyncRelationBrand.Tests

#print axioms JsProof.Test262.AsyncRelationBrand.lex
#print axioms JsProof.Test262.AsyncRelationBrand.Program
#print axioms JsProof.Test262.AsyncRelationBrand.Read.declaration
#print axioms JsProof.Test262.AsyncRelationBrand.Read.call
#print axioms JsProof.Test262.AsyncRelationBrand.Read.compare
#print axioms JsProof.Test262.AsyncRelationBrand.Read.chain
#print axioms JsProof.Test262.AsyncRelationBrand.parse
#print axioms JsProof.Test262.AsyncRelationBrand.parse_iff
#print axioms JsProof.Test262.AsyncRelationBrand.source
#print axioms JsProof.Test262.AsyncRelationBrand.thenKey
#print axioms JsProof.Test262.AsyncRelationBrand.Scope
#print axioms JsProof.Test262.AsyncRelationBrand.method
#print axioms JsProof.Test262.AsyncRelationBrand.prepare
#print axioms JsProof.Test262.AsyncRelationBrand.Ready
#print axioms JsProof.Test262.AsyncRelationBrand.prepare_iff
#print axioms JsProof.Test262.AsyncRelationBrand.gate
#print axioms JsProof.Test262.AsyncRelationBrand.resume
#print axioms JsProof.Test262.AsyncRelationBrand.resumed
#print axioms JsProof.Test262.AsyncRelationBrand.start
#print axioms JsProof.Test262.AsyncRelationBrand.started
#print axioms JsProof.Test262.AsyncRelationBrand.Order
#print axioms JsProof.Test262.AsyncRelationBrand.offer
#print axioms JsProof.Test262.AsyncRelationBrand.applyOrder
#print axioms JsProof.Test262.AsyncRelationBrand.issue
#print axioms JsProof.Test262.AsyncRelationBrand.issued
#print axioms JsProof.Test262.AsyncRelationBrand.Observation
#print axioms JsProof.Test262.AsyncRelationBrand.World
#print axioms JsProof.Test262.AsyncRelationBrand.launch
#print axioms JsProof.Test262.AsyncRelationBrand.launched
#print axioms JsProof.Test262.AsyncRelationBrand.Plan
#print axioms JsProof.Test262.AsyncRelationBrand.compare
#print axioms JsProof.Test262.AsyncRelationBrand.plan
#print axioms JsProof.Test262.AsyncRelationBrand.handle
#print axioms JsProof.Test262.AsyncRelationBrand.engine
#print axioms JsProof.Test262.AsyncRelationBrand.dispatch
#print axioms JsProof.Test262.AsyncRelationBrand.fifo
#print axioms JsProof.Test262.AsyncRelationBrand.after_await
#print axioms JsProof.Test262.AsyncRelationBrand.returned
#print axioms JsProof.Test262.AsyncRelationBrand.sequence
#print axioms JsProof.Test262.AsyncRelationBrand.stages
#print axioms JsProof.Test262.AsyncRelationBrand.drain
#print axioms JsProof.Test262.AsyncRelationBrand.forward
#print axioms JsProof.Test262.AsyncRelationBrand.reverse
#print axioms JsProof.Test262.AsyncRelationBrand.drain_iff
#print axioms JsProof.Test262.AsyncRelationBrand.budget
#print axioms JsProof.Test262.AsyncRelationBrand.clean
#print axioms JsProof.Test262.AsyncRelationBrand.fulfilled
#print axioms JsProof.Test262.AsyncRelationBrand.check
#print axioms JsProof.Test262.AsyncRelationBrand.Effects
#print axioms JsProof.Test262.AsyncRelationBrand.check_iff
#print axioms JsProof.Test262.AsyncRelationBrand.Pass
#print axioms JsProof.Test262.AsyncRelationBrand.pass_both
#print axioms JsProof.Test262.AsyncRelationBrand.replay
#print axioms JsProof.Test262.AsyncRelationBrand.Pass.behavior
#print axioms JsProof.Test262.AsyncRelationBrand.verdict
#print axioms JsProof.Test262.AsyncRelationBrand.exact_answers
#print axioms JsProof.Test262.AsyncRelationBrand.observe
#print axioms JsProof.Test262.AsyncRelationBrand.failed_first
#print axioms JsProof.Test262.AsyncRelationBrand.failed_second
#print axioms JsProof.Test262.AsyncRelationBrand.Tests.reverseOrder
#print axioms JsProof.Test262.AsyncRelationBrand.Tests.budgetShort
#print axioms JsProof.Test262.AsyncRelationBrand.Tests.denied
#print axioms JsProof.Test262.AsyncRelationBrand.Tests.firstError
#print axioms JsProof.Test262.AsyncRelationBrand.Tests.secondError
#print axioms JsProof.Test262.AsyncRelationBrand.Tests.splitAsync
#print axioms JsProof.Test262.AsyncRelationBrand.Tests.splitReturn
#print axioms JsProof.Test262.AsyncRelationBrand.Tests.noCompletion
