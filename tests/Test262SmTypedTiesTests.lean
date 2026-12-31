import Test262SmTypedTies
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmTypedTies.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : compared .nan (GeneratorMeta.num 3) (GeneratorMeta.num 2) = some (.ofNat 0) := by kernel_rfl
example : result .nan = Values.Number.nan := rfl

example : inspect "let ta=new Int32Array([3,2,2]).sort(()=>0);assert.sameValue(ta[0],3);assert.sameValue(ta[1],2);let tb=new Int32Array([3,2,2]).sort(()=>NaN);assert.sameValue(tb[0],3);assert.sameValue(tb[1],2);" = some true := by kernel_rfl
example : inspect "let ta=new Int32Array([3,2,2]).sort(()=>0);assert.sameValue(ta[0],2);assert.sameValue(ta[1],2);let tb=new Int32Array([3,2,2]).sort(()=>NaN);assert.sameValue(tb[0],3);assert.sameValue(tb[1],2);" = some false := by kernel_rfl
example : inspect "let ta=new Int32Array([3,2,2]).sort(()=>0);assert.sameValue(ta[0],3);assert.sameValue(ta[1],2);let tb=new Int32Array([3,2,2]).sort(()=>undefined);assert.sameValue(tb[0],3);assert.sameValue(tb[1],2);" = none := by kernel_rfl
example : inspect "let ta=new Int32Array([3,2,2]).sort(()\n=>0);assert.sameValue(ta[0],3);assert.sameValue(ta[1],2);let tb=new Int32Array([3,2,2]).sort(()=>NaN);assert.sameValue(tb[0],3);assert.sameValue(tb[1],2);" = none := by kernel_rfl
example : inspect "let ta=new Int32Array([3,2,2]).sort(()=>0);assert.sameValue(ta[0],3);assert.sameValue(ta[1],2);let tb=new Int32Array([3,2,2]).sort(()=>NaN);assert.sameValue(tb[0],3);assert.sameValue(ta[1],2);" = none := by kernel_rfl
example : inspect "let ta=new Int32Array([3,2,2]).sort(()=>0);assert.sameValue(ta[0],3);assert.sameValue(ta[1],2);let tb=new Int32Array([3,2,2]).sort(()=>NaN);assert.sameValue(tb[1],3);assert.sameValue(tb[1],2);" = none := by kernel_rfl
example : inspect "let ta=new Int32Array([3]).sort(()=>0);assert.sameValue(ta[0],3);assert.sameValue(ta[1],2);let tb=new Int32Array([3,2,2]).sort(()=>NaN);assert.sameValue(tb[0],3);assert.sameValue(tb[1],2);" = some false := by kernel_rfl

end JsProof.Test262.SmTypedTies.Tests

#print axioms JsProof.Test262.SmTypedTies.Body
#print axioms JsProof.Test262.SmTypedTies.result
#print axioms JsProof.Test262.SmTypedTies.invoke
#print axioms JsProof.Test262.SmTypedTies.compared
#print axioms JsProof.Test262.SmTypedTies.rank
#print axioms JsProof.Test262.SmTypedTies.Compared
#print axioms JsProof.Test262.SmTypedTies.tied
#print axioms JsProof.Test262.SmTypedTies.schedules
#print axioms JsProof.Test262.SmTypedTies.unchanged
#print axioms JsProof.Test262.SmTypedTies.all_equal
#print axioms JsProof.Test262.SmTypedTies.Row
#print axioms JsProof.Test262.SmTypedTies.check
#print axioms JsProof.Test262.SmTypedTies.Shows
#print axioms JsProof.Test262.SmTypedTies.shows
#print axioms JsProof.Test262.SmTypedTies.Executed
#print axioms JsProof.Test262.SmTypedTies.Verified
#print axioms JsProof.Test262.SmTypedTies.check_iff
#print axioms JsProof.Test262.SmTypedTies.Executed.anyResult
#print axioms JsProof.Test262.SmTypedTies.lex
#print axioms JsProof.Test262.SmTypedTies.piece
#print axioms JsProof.Test262.SmTypedTies.scheme
#print axioms JsProof.Test262.SmTypedTies.Program
#print axioms JsProof.Test262.SmTypedTies.expect
#print axioms JsProof.Test262.SmTypedTies.callback
#print axioms JsProof.Test262.SmTypedTies.read
#print axioms JsProof.Test262.SmTypedTies.parse
#print axioms JsProof.Test262.SmTypedTies.approved
#print axioms JsProof.Test262.SmTypedTies.Runs
#print axioms JsProof.Test262.SmTypedTies.approved_iff
#print axioms JsProof.Test262.SmTypedTies.Runs.sameOrder
#print axioms JsProof.Test262.SmTypedTies.Pass
#print axioms JsProof.Test262.SmTypedTies.verified
#print axioms JsProof.Test262.SmTypedTies.Pass.replay
