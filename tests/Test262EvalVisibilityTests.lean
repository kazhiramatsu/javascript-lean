import Test262EvalVisibility
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.EvalVisibility.Tests

open FunctionAccess (Mode)

def accepts (mode : Mode) (src : String) : Bool :=
  match lex src with
  | .ok ts => match read mode ts with
    | some p => check p
    | none => false
  | .error _ => false

def direct (x : String) :=
  "function testcase(){var x=9;function inner(){eval('var x=13');" ++
  "assert.sameValue(x," ++ x ++ ",'x');}inner();}testcase();"

theorem caller : accepts .sloppy (direct "13") = true := by kernel_rfl

def comma (x : String) :=
  "(function(){var x=7;(0,eval)('var x=10;');assert.sameValue(x," ++ x ++
  ",'x');}());assert.sameValue(x,10);"

theorem split : accepts .both (comma "7") = true := by kernel_rfl
theorem staleCaller : accepts .sloppy (direct "9") = false := by kernel_rfl

theorem crossedRealm : accepts .both (comma "10") = false := by kernel_rfl

theorem privateRead : accepts .strict ("function testcase(){eval('function fun(x){return x}');" ++
    "assert.sameValue(typeof (fun),'undefined');} testcase();") = true := by kernel_rfl

theorem hiddenWrite : accepts .strict
    "eval('var x=42');assert.throws(ReferenceError,function(){x=8;});" =
    true := by kernel_rfl

theorem wrongCaller : accepts .both
    "eval('var x=42');assert.throws(ReferenceError,function(){x=8;});" =
    false := by kernel_rfl

def indirect (d : String) :=
  "if(!('foo' in this)){(1,eval)('" ++ d ++ "var foo=22;');" ++
  "if('foo' in this){throw new Test262Error('Strict indirect eval leaked a top level declaration');}}"

theorem noLeak : accepts .both (indirect "\"use strict\";") = true := by kernel_rfl

theorem notStrict : accepts .both (indirect "") = false := by kernel_rfl

theorem lookalike : accepts .both (indirect "\"use\\\\x20strict\";") = false := by kernel_rfl

theorem quotedName : inner (GeneratorMeta.ascii "var funX=0") = none := by kernel_rfl

theorem forbiddenBreak :
    inner (GeneratorMeta.ascii "function fun(x){return\nx}") = none := by kernel_rfl

theorem rejectRead : accepts .strict
    "eval('var x=42');assert.throws(ReferenceError,function(){x;});" =
    false := by kernel_rfl

theorem wrongName : accepts .strict ("function testcase(){eval('function fun(){}');" ++
    "assert.sameValue(typeof foo,'undefined');}testcase();") = false := by kernel_rfl

end JsProof.Test262.EvalVisibility.Tests

#print axioms JsProof.Test262.EvalVisibility.Code
#print axioms JsProof.Test262.EvalVisibility.Code.function
#print axioms JsProof.Test262.EvalVisibility.Body
#print axioms JsProof.Test262.EvalVisibility.subject
#print axioms JsProof.Test262.EvalVisibility.statement
#print axioms JsProof.Test262.EvalVisibility.inner
#print axioms JsProof.Test262.EvalVisibility.Recovered
#print axioms JsProof.Test262.EvalVisibility.recovered
#print axioms JsProof.Test262.EvalVisibility.decode
#print axioms JsProof.Test262.EvalVisibility.Test
#print axioms JsProof.Test262.EvalVisibility.Test.scope
#print axioms JsProof.Test262.EvalVisibility.Test.localCall
#print axioms JsProof.Test262.EvalVisibility.Scenario
#print axioms JsProof.Test262.EvalVisibility.Program
#print axioms JsProof.Test262.EvalVisibility.lex
#print axioms JsProof.Test262.EvalVisibility.Read.Form
#print axioms JsProof.Test262.EvalVisibility.Read.start
#print axioms JsProof.Test262.EvalVisibility.Read.stop
#print axioms JsProof.Test262.EvalVisibility.Read.beginCall
#print axioms JsProof.Test262.EvalVisibility.Read.endCall
#print axioms JsProof.Test262.EvalVisibility.Read.letCall
#print axioms JsProof.Test262.EvalVisibility.Read.variableInit
#print axioms JsProof.Test262.EvalVisibility.Read.expect
#print axioms JsProof.Test262.EvalVisibility.Read.expectString
#print axioms JsProof.Test262.EvalVisibility.Read.compare
#print axioms JsProof.Test262.EvalVisibility.Read.typeName
#print axioms JsProof.Test262.EvalVisibility.Read.privateFn
#print axioms JsProof.Test262.EvalVisibility.Read.nestedVar
#print axioms JsProof.Test262.EvalVisibility.Read.globalVar
#print axioms JsProof.Test262.EvalVisibility.Read.strictWrite
#print axioms JsProof.Test262.EvalVisibility.Read.distinct
#print axioms JsProof.Test262.EvalVisibility.Read.noLeak
#print axioms JsProof.Test262.EvalVisibility.Read.fits
#print axioms JsProof.Test262.EvalVisibility.Read.script
#print axioms JsProof.Test262.EvalVisibility.Read.admitted
#print axioms JsProof.Test262.EvalVisibility.read
#print axioms JsProof.Test262.EvalVisibility.read_iff
#print axioms JsProof.Test262.EvalVisibility.argument
#print axioms JsProof.Test262.EvalVisibility.testcase
#print axioms JsProof.Test262.EvalVisibility.start
#print axioms JsProof.Test262.EvalVisibility.assign
#print axioms JsProof.Test262.EvalVisibility.reflects
#print axioms JsProof.Test262.EvalVisibility.complete
#print axioms JsProof.Test262.EvalVisibility.evaluate
#print axioms JsProof.Test262.EvalVisibility.engine
#print axioms JsProof.Test262.EvalVisibility.Evaluated
#print axioms JsProof.Test262.EvalVisibility.evaluate_iff
#print axioms JsProof.Test262.EvalVisibility.Evaluated.private_frame
#print axioms JsProof.Test262.EvalVisibility.Evaluated.indirect_frame
#print axioms JsProof.Test262.EvalVisibility.Evaluated.numeric
#print axioms JsProof.Test262.EvalVisibility.strictScope
#print axioms JsProof.Test262.EvalVisibility.throwWrite
#print axioms JsProof.Test262.EvalVisibility.FailedWrite
#print axioms JsProof.Test262.EvalVisibility.throwWrite_iff
#print axioms JsProof.Test262.EvalVisibility.FailedWrite.unchanged
#print axioms JsProof.Test262.EvalVisibility.typeOf
#print axioms JsProof.Test262.EvalVisibility.unresolved
#print axioms JsProof.Test262.EvalVisibility.defined
#print axioms JsProof.Test262.EvalVisibility.compare
#print axioms JsProof.Test262.EvalVisibility.nestOwner
#print axioms JsProof.Test262.EvalVisibility.Scenario.strict
#print axioms JsProof.Test262.EvalVisibility.observe
#print axioms JsProof.Test262.EvalVisibility.strict_error
#print axioms JsProof.Test262.EvalVisibility.split_read
#print axioms JsProof.Test262.EvalVisibility.no_leak
#print axioms JsProof.Test262.EvalVisibility.run
#print axioms JsProof.Test262.EvalVisibility.Witness
#print axioms JsProof.Test262.EvalVisibility.run_iff
#print axioms JsProof.Test262.EvalVisibility.works
#print axioms JsProof.Test262.EvalVisibility.Observed
#print axioms JsProof.Test262.EvalVisibility.works_iff
#print axioms JsProof.Test262.EvalVisibility.check
#print axioms JsProof.Test262.EvalVisibility.check_iff
#print axioms JsProof.Test262.EvalVisibility.Witness.no_leak
#print axioms JsProof.Test262.EvalVisibility.Pass
#print axioms JsProof.Test262.EvalVisibility.pass
#print axioms JsProof.Test262.EvalVisibility.pass_both
#print axioms JsProof.Test262.EvalVisibility.replay
#print axioms JsProof.Test262.EvalVisibility.Pass.effects
#print axioms JsProof.Test262.EvalVisibility.Tests.caller
#print axioms JsProof.Test262.EvalVisibility.Tests.split
#print axioms JsProof.Test262.EvalVisibility.Tests.staleCaller
#print axioms JsProof.Test262.EvalVisibility.Tests.crossedRealm
#print axioms JsProof.Test262.EvalVisibility.Tests.privateRead
#print axioms JsProof.Test262.EvalVisibility.Tests.hiddenWrite
#print axioms JsProof.Test262.EvalVisibility.Tests.wrongCaller
#print axioms JsProof.Test262.EvalVisibility.Tests.noLeak
#print axioms JsProof.Test262.EvalVisibility.Tests.notStrict
#print axioms JsProof.Test262.EvalVisibility.Tests.lookalike
#print axioms JsProof.Test262.EvalVisibility.Tests.quotedName
#print axioms JsProof.Test262.EvalVisibility.Tests.forbiddenBreak
#print axioms JsProof.Test262.EvalVisibility.Tests.rejectRead
#print axioms JsProof.Test262.EvalVisibility.Tests.wrongName
