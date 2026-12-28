import Test262StatementPairEval
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.StatementPairEval.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p

def array (v : String) := "var result=eval('function fn(){}[7];');" ++
  "assert.sameValue(Object.getPrototypeOf(result),Array.prototype);" ++
  "assert.sameValue(result.length,1);assert.sameValue(result[0]," ++ v ++ ");"

theorem elements : test (array "7") = true := by kernel_rfl
theorem mismatch : test (array "8") = false := by kernel_rfl
theorem scope : test "var result=eval('class C{}()=>{return 19;};');assert.sameValue(result(),19);" = true := by kernel_rfl
theorem overwritten : test "var result=eval('{length:5}{}');var expected=7;assert.sameValue(result,expected);" = false := by kernel_rfl
theorem captured : test "var result=eval('{}() => result;');" = false := by kernel_rfl
theorem reentry : test "var result=eval('{}[];eval(7);');" = false := by kernel_rfl
theorem noProbes (strict : Bool) : finish strict [] = (StatementPair.Place.script strict).seed := rfl
theorem one (strict : Bool) (p : Probe) : finish strict [p] = some .undef := rfl


end JsProof.Test262.StatementPairEval.Tests

#print axioms JsProof.Test262.StatementPairEval.Left
#print axioms JsProof.Test262.StatementPairEval.Right
#print axioms JsProof.Test262.StatementPairEval.Probe
#print axioms JsProof.Test262.StatementPairEval.Program
#print axioms JsProof.Test262.StatementPairEval.lex
#print axioms JsProof.Test262.StatementPairEval.Read.left
#print axioms JsProof.Test262.StatementPairEval.Read.right
#print axioms JsProof.Test262.StatementPairEval.Read.extra
#print axioms JsProof.Test262.StatementPairEval.Read.probe
#print axioms JsProof.Test262.StatementPairEval.Read.more
#print axioms JsProof.Test262.StatementPairEval.Read.expected
#print axioms JsProof.Test262.StatementPairEval.parse
#print axioms JsProof.Test262.StatementPairEval.recover
#print axioms JsProof.Test262.StatementPairEval.recovered
#print axioms JsProof.Test262.StatementPairEval.site
#print axioms JsProof.Test262.StatementPairEval.completion
#print axioms JsProof.Test262.StatementPairEval.converted
#print axioms JsProof.Test262.StatementPairEval.engine
#print axioms JsProof.Test262.StatementPairEval.inherited
#print axioms JsProof.Test262.StatementPairEval.call
#print axioms JsProof.Test262.StatementPairEval.Called
#print axioms JsProof.Test262.StatementPairEval.Called.perform_iff
#print axioms JsProof.Test262.StatementPairEval.call_iff
#print axioms JsProof.Test262.StatementPairEval.Called.exposes
#print axioms JsProof.Test262.StatementPairEval.heap
#print axioms JsProof.Test262.StatementPairEval.root
#print axioms JsProof.Test262.StatementPairEval.references
#print axioms JsProof.Test262.StatementPairEval.reserve
#print axioms JsProof.Test262.StatementPairEval.reserved
#print axioms JsProof.Test262.StatementPairEval.write
#print axioms JsProof.Test262.StatementPairEval.written
#print axioms JsProof.Test262.StatementPairEval.writeExpected
#print axioms JsProof.Test262.StatementPairEval.commit
#print axioms JsProof.Test262.StatementPairEval.committed
#print axioms JsProof.Test262.StatementPairEval.propertyRead
#print axioms JsProof.Test262.StatementPairEval.invoke
#print axioms JsProof.Test262.StatementPairEval.invoked
#print axioms JsProof.Test262.StatementPairEval.readPrototype
#print axioms JsProof.Test262.StatementPairEval.prototype_read
#print axioms JsProof.Test262.StatementPairEval.Left.value
#print axioms JsProof.Test262.StatementPairEval.Right.value
#print axioms JsProof.Test262.StatementPairEval.Probe.compare
#print axioms JsProof.Test262.StatementPairEval.compared
#print axioms JsProof.Test262.StatementPairEval.Log
#print axioms JsProof.Test262.StatementPairEval.confirm
#print axioms JsProof.Test262.StatementPairEval.Checked
#print axioms JsProof.Test262.StatementPairEval.confirm_iff
#print axioms JsProof.Test262.StatementPairEval.Checked.count
#print axioms JsProof.Test262.StatementPairEval.lexical
#print axioms JsProof.Test262.StatementPairEval.reserved_group
#print axioms JsProof.Test262.StatementPairEval.reserved_class
#print axioms JsProof.Test262.StatementPairEval.local_only
#print axioms JsProof.Test262.StatementPairEval.visible
#print axioms JsProof.Test262.StatementPairEval.prepared
#print axioms JsProof.Test262.StatementPairEval.unchanged_head
#print axioms JsProof.Test262.StatementPairEval.unchanged_last
#print axioms JsProof.Test262.StatementPairEval.visibility
#print axioms JsProof.Test262.StatementPairEval.Outcome
#print axioms JsProof.Test262.StatementPairEval.finish
#print axioms JsProof.Test262.StatementPairEval.execute
#print axioms JsProof.Test262.StatementPairEval.Finished
#print axioms JsProof.Test262.StatementPairEval.execute_iff
#print axioms JsProof.Test262.StatementPairEval.Finished.effects
#print axioms JsProof.Test262.StatementPairEval.Action
#print axioms JsProof.Test262.StatementPairEval.asserted
#print axioms JsProof.Test262.StatementPairEval.assertions
#print axioms JsProof.Test262.StatementPairEval.Checked.assertions
#print axioms JsProof.Test262.StatementPairEval.initializing
#print axioms JsProof.Test262.StatementPairEval.scriptBody
#print axioms JsProof.Test262.StatementPairEval.Finished.outer
#print axioms JsProof.Test262.StatementPairEval.Verified
#print axioms JsProof.Test262.StatementPairEval.verified_iff
#print axioms JsProof.Test262.StatementPairEval.check
#print axioms JsProof.Test262.StatementPairEval.Effects
#print axioms JsProof.Test262.StatementPairEval.check_iff
#print axioms JsProof.Test262.StatementPairEval.Pass
#print axioms JsProof.Test262.StatementPairEval.pass_both
#print axioms JsProof.Test262.StatementPairEval.replay
#print axioms JsProof.Test262.StatementPairEval.Pass.behavior
#print axioms JsProof.Test262.StatementPairEval.Tests.elements
#print axioms JsProof.Test262.StatementPairEval.Tests.mismatch
#print axioms JsProof.Test262.StatementPairEval.Tests.scope
#print axioms JsProof.Test262.StatementPairEval.Tests.overwritten
#print axioms JsProof.Test262.StatementPairEval.Tests.captured
#print axioms JsProof.Test262.StatementPairEval.Tests.reentry
#print axioms JsProof.Test262.StatementPairEval.Tests.noProbes
#print axioms JsProof.Test262.StatementPairEval.Tests.one
