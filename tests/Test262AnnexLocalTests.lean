import Test262AnnexLocal
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AnnexLocal.Tests

def test (s : String) (collision : Bool := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => checkKind collision p


def invokeProbe (args : String) := "(function(" ++ args ++
  "){assert.sameValue(arguments.toString(),'[object Arguments]');{" ++
  "assert.sameValue(arguments(),undefined);function arguments(){}" ++
  "assert.sameValue(arguments(),undefined);}assert.sameValue(typeof arguments,'function');}());"

def callThree := invokeProbe "" ++ invokeProbe "x" ++ invokeProbe "..._"
def explicit (expected : String) := "(function(arguments){assert.sameValue(typeof arguments,'number');" ++
  "{function arguments(){}}assert.sameValue(typeof arguments,'" ++ expected ++ "');}(8));"

example : test (callThree ++ explicit "number") = true := by kernel_rfl
example : test (callThree ++ explicit "function") = false := by kernel_rfl
example : test (callThree ++ explicit "number") true = false := by kernel_rfl
example : test (invokeProbe "arguments" ++ callThree) = false := by kernel_rfl

def outerTest := "function g(){{function f(){return 7;}{function f(){return 4;}}}assert.sameValue(f(),"
example : test (outerTest ++ "7);}g();") = true := by kernel_rfl
example : test (outerTest ++ "4);}g();") = false := by kernel_rfl
example : test (outerTest ++ "7);}") = false := by kernel_rfl

def trial (f : String) := "var err1,err2;(function(){try{f;}catch(exception){err1=exception;}" ++
  f ++ "try{f;}catch(exception){err2=exception;}}());assert.sameValue(err1,undefined);assert.sameValue(err2,undefined);"
example : test (trial "{function f(){}}") = true := by kernel_rfl
example : test (trial "switch(1){default:function f(){}}") = true := by kernel_rfl
example : test (trial "switch(1){case 1:function f(){}}") = true := by kernel_rfl
example : test (trial "switch(1){case 2:function f(){}}") = false := by kernel_rfl
example : test (trial "{function f(){return 2;}}") = false := by kernel_rfl

def twice := "{function a(){} function a(){/*empty*/}}"
def labels := "switch(x){case 1:function a(){} case 2:function a(){}}"
example : test twice = true := by kernel_rfl
example : test twice true = false := by kernel_rfl
example : test (twice ++ "a();") = false := by kernel_rfl
example : test ("let x\n " ++ labels) = true := by kernel_rfl
example : test ("let x " ++ labels) = false := by kernel_rfl
example : test "{function a(){}let a;}" = false := by kernel_rfl

def crossingTest (code : String) := "if(true){function test262Fn(){}}" ++
  "assert.throws(SyntaxError,function(){$262.evalScript('" ++ code ++
  "');});assert.throws(ReferenceError,function(){x;},'unresolved');"
def body := "var x;/*conflict*/let test262Fn;"
example : test (crossingTest body) true = true := by kernel_rfl
example : test (crossingTest body) false = false := by kernel_rfl
example : test (crossingTest (body ++ "x;")) true = false := by kernel_rfl
example : test (crossingTest "var x;let z;") true = false := by kernel_rfl
example : test (crossingTest "var x;") true = false := by kernel_rfl
example : test (crossingTest "var x;let test262Fn;" ++ ";") true = false := by kernel_rfl


end JsProof.Test262.AnnexLocal.Tests

#print axioms JsProof.Test262.AnnexLocal.Params
#print axioms JsProof.Test262.AnnexLocal.Params.formals
#print axioms JsProof.Test262.AnnexLocal.Params.mapped
#print axioms JsProof.Test262.AnnexLocal.no_mapping
#print axioms JsProof.Test262.AnnexLocal.argumentsObject
#print axioms JsProof.Test262.AnnexLocal.tag
#print axioms JsProof.Test262.AnnexLocal.tagged
#print axioms JsProof.Test262.AnnexLocal.named
#print axioms JsProof.Test262.AnnexLocal.callable
#print axioms JsProof.Test262.AnnexLocal.cell
#print axioms JsProof.Test262.AnnexLocal.assign
#print axioms JsProof.Test262.AnnexLocal.assigned
#print axioms JsProof.Test262.AnnexLocal.enterArguments
#print axioms JsProof.Test262.AnnexLocal.implicit_published
#print axioms JsProof.Test262.AnnexLocal.parameter
#print axioms JsProof.Test262.AnnexLocal.retained
#print axioms JsProof.Test262.AnnexLocal.calls
#print axioms JsProof.Test262.AnnexLocal.four
#print axioms JsProof.Test262.AnnexLocal.outer
#print axioms JsProof.Test262.AnnexLocal.shadows
#print axioms JsProof.Test262.AnnexLocal.nested
#print axioms JsProof.Test262.AnnexLocal.nest
#print axioms JsProof.Test262.AnnexLocal.Capture
#print axioms JsProof.Test262.AnnexLocal.attempt
#print axioms JsProof.Test262.AnnexLocal.caught
#print axioms JsProof.Test262.AnnexLocal.observed
#print axioms JsProof.Test262.AnnexLocal.readback
#print axioms JsProof.Test262.AnnexLocal.Decl
#print axioms JsProof.Test262.AnnexLocal.wellDeclared
#print axioms JsProof.Test262.AnnexLocal.duplicate_rule
#print axioms JsProof.Test262.AnnexLocal.repeated
#print axioms JsProof.Test262.AnnexLocal.last
#print axioms JsProof.Test262.AnnexLocal.doubleBlock
#print axioms JsProof.Test262.AnnexLocal.no_alias
#print axioms JsProof.Test262.AnnexLocal.Record
#print axioms JsProof.Test262.AnnexLocal.publish
#print axioms JsProof.Test262.AnnexLocal.lasting
#print axioms JsProof.Test262.AnnexLocal.Rejection
#print axioms JsProof.Test262.AnnexLocal.nextScript
#print axioms JsProof.Test262.AnnexLocal.unresolved
#print axioms JsProof.Test262.AnnexLocal.conflict
#print axioms JsProof.Test262.AnnexLocal.unchanged
#print axioms JsProof.Test262.AnnexLocal.stopped
#print axioms JsProof.Test262.AnnexLocal.argumentSequence
#print axioms JsProof.Test262.AnnexLocal.implicitValues
#print axioms JsProof.Test262.AnnexLocal.expectedArguments
#print axioms JsProof.Test262.AnnexLocal.fourteen
#print axioms JsProof.Test262.AnnexLocal.secondScript
#print axioms JsProof.Test262.AnnexLocal.Topic
#print axioms JsProof.Test262.AnnexLocal.Topic.host
#print axioms JsProof.Test262.AnnexLocal.Program
#print axioms JsProof.Test262.AnnexLocal.Output
#print axioms JsProof.Test262.AnnexLocal.Topic.model
#print axioms JsProof.Test262.AnnexLocal.Topic.valid
#print axioms JsProof.Test262.AnnexLocal.execute
#print axioms JsProof.Test262.AnnexLocal.recovered
#print axioms JsProof.Test262.AnnexLocal.execute_iff
#print axioms JsProof.Test262.AnnexLocal.lex
#print axioms JsProof.Test262.AnnexLocal.callArguments
#print axioms JsProof.Test262.AnnexLocal.typeArguments
#print axioms JsProof.Test262.AnnexLocal.declareArguments
#print axioms JsProof.Test262.AnnexLocal.procedure
#print axioms JsProof.Test262.AnnexLocal.special
#print axioms JsProof.Test262.AnnexLocal.twoLevels
#print axioms JsProof.Test262.AnnexLocal.monitor
#print axioms JsProof.Test262.AnnexLocal.guardedReads
#print axioms JsProof.Test262.AnnexLocal.declareA
#print axioms JsProof.Test262.AnnexLocal.both
#print axioms JsProof.Test262.AnnexLocal.neither
#print axioms JsProof.Test262.AnnexLocal.assertThrows
#print axioms JsProof.Test262.AnnexLocal.crossing
#print axioms JsProof.Test262.AnnexLocal.readProgram
#print axioms JsProof.Test262.AnnexLocal.parse
#print axioms JsProof.Test262.AnnexLocal.consumed
#print axioms JsProof.Test262.AnnexLocal.Program.wanted
#print axioms JsProof.Test262.AnnexLocal.checkKind
#print axioms JsProof.Test262.AnnexLocal.Verified
#print axioms JsProof.Test262.AnnexLocal.check_iff
#print axioms JsProof.Test262.AnnexLocal.Pass
#print axioms JsProof.Test262.AnnexLocal.pass_sloppy
#print axioms JsProof.Test262.AnnexLocal.replay
#print axioms JsProof.Test262.AnnexLocal.no_strict
#print axioms JsProof.Test262.AnnexLocal.Pass.observes
#print axioms JsProof.Test262.AnnexLocal.Pass.host
