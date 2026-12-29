import Test262ThisDynamic
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ThisDynamic.Tests

def test (s : String) (strict := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds strict p


def capturedType (op body check : String) :=
  "var f=" ++ op ++ "(\"" ++ body ++ "\");assert." ++ check ++ "(f(),'undefined');"
def contextPair (body : String) :=
  "var global=this;function testcase(){" ++ body ++ "}testcase();"
def two := "assert.sameValue(eval('typeof this'),'undefined');assert.notSameValue(eval('this'),global);"
def aliasBody := "var my_eval=eval;"
def strictTarget := "function f(){'use strict';return this===undefined;};"
def sloppyTarget := "this.f=function(){return this!==undefined;};"
def checked (op : String) := "assert(" ++ op ++ ");"
def branch (op : String) := "if(! (" ++ op ++ ")){throw 'receiver';}"
def strictBody := "\\\"use strict\\\";\\nreturn typeof this;"
def plainBody := "return typeof this;"
def dynamic := "new Function(\"\\\"use strict\\\";return f();\")()"
def direct := "eval('f();')"
def wrap (op : String) := "(function(){'use strict';return " ++ op ++ ";})()"

example : test (capturedType "Function" plainBody "notSameValue") true = true := by kernel_rfl
example : test (capturedType "new Function" plainBody "notSameValue") true = true := by kernel_rfl
example : test (capturedType "Function" strictBody "sameValue") = true := by kernel_rfl
example : test (capturedType "new Function" strictBody "sameValue") = true := by kernel_rfl
example : test (capturedType "new Function" strictBody "notSameValue") = false := by kernel_rfl
example : test (capturedType "Function" plainBody "sameValue") true = false := by kernel_rfl
example : test (contextPair two) true = true := by kernel_rfl
example : test (contextPair two) = false := by kernel_rfl
example : test (contextPair (aliasBody ++ "assert.sameValue(my_eval('this'),global);")) true = true := by kernel_rfl
example : test (contextPair (aliasBody ++ "assert.sameValue(my_eval('this'),this);")) true = false := by kernel_rfl
example : test (contextPair (aliasBody ++ "assert.sameValue(my_eval(\"'use strict';this\"),this);")) = true := by kernel_rfl
example : test "var f=Function('return typeof this;');if(f()==='undefined'){throw 'bad';}" true = true := by kernel_rfl
example : test "var f=Function(\"'use strict';return typeof this;\");if(f()!=='undefined'){throw 'bad';}" = true := by kernel_rfl
example : test "if(eval(\"'use strict';this\")!==this){throw 'bad';}" = true := by kernel_rfl
example : test (aliasBody ++ "if(my_eval('this')!==this){throw 'bad';}") true = true := by kernel_rfl
example : test (strictTarget ++ checked direct) = true := by kernel_rfl
example : test (strictTarget ++ branch "Function('return f();')()") = true := by kernel_rfl
example : test (strictTarget ++ checked "(new Function('return f();'))()") = true := by kernel_rfl
example : test (sloppyTarget ++ checked (wrap direct)) = true := by kernel_rfl
example : test (sloppyTarget ++ branch (wrap dynamic)) = true := by kernel_rfl
example : test (sloppyTarget ++ checked (wrap dynamic)) true = false := by kernel_rfl
example : test (strictTarget ++ branch "new Function('return f();')") = false := by kernel_rfl
example : test (strictTarget ++ checked "Function('return f(); f();')()") = false := by kernel_rfl
example : test (strictTarget ++ checked "Function('return\\nf();')()") = false := by kernel_rfl
example : test (strictTarget ++ checked "Function('x','return f();')()") = false := by kernel_rfl
example : test (strictTarget ++ checked "eval('return f();')") = false := by kernel_rfl
example : test (strictTarget ++ checked "eval('f()','this')") = false := by kernel_rfl
example : test (strictTarget ++ checked "eval('f();this')") = false := by kernel_rfl
example : test "if(my_eval('this')!==this){throw 'bad';}" = false := by kernel_rfl
example : test "if(eval('this')!==this){throw\n'bad';}" = false := by kernel_rfl
example : test ("function f(){'use\\x20strict';return this===undefined;};" ++ checked direct) = false := by kernel_rfl
example : test (capturedType "Function" "'use\\\\x20strict';return typeof this;" "sameValue") = false := by kernel_rfl
example : test (strictTarget ++ branch "(new Function('return f();')()") = false := by kernel_rfl
example : test (strictTarget ++ checked direct ++ "f();") = false := by kernel_rfl


end JsProof.Test262.ThisDynamic.Tests

#print axioms JsProof.Test262.ThisDynamic.Origin
#print axioms JsProof.Test262.ThisDynamic.form
#print axioms JsProof.Test262.ThisDynamic.argument
#print axioms JsProof.Test262.ThisDynamic.prepared
#print axioms JsProof.Test262.ThisDynamic.intrinsic
#print axioms JsProof.Test262.ThisDynamic.Query
#print axioms JsProof.Test262.ThisDynamic.Code
#print axioms JsProof.Test262.ThisDynamic.term
#print axioms JsProof.Test262.ThisDynamic.body
#print axioms JsProof.Test262.ThisDynamic.Source
#print axioms JsProof.Test262.ThisDynamic.compile
#print axioms JsProof.Test262.ThisDynamic.Compiled
#print axioms JsProof.Test262.ThisDynamic.compiled_iff
#print axioms JsProof.Test262.ThisDynamic.Compiled.recovered
#print axioms JsProof.Test262.ThisDynamic.Context
#print axioms JsProof.Test262.ThisDynamic.enter
#print axioms JsProof.Test262.ThisDynamic.entered
#print axioms JsProof.Test262.ThisDynamic.context
#print axioms JsProof.Test262.ThisDynamic.direct
#print axioms JsProof.Test262.ThisDynamic.indirect
#print axioms JsProof.Test262.ThisDynamic.made
#print axioms JsProof.Test262.ThisDynamic.Target
#print axioms JsProof.Test262.ThisDynamic.Target.mode
#print axioms JsProof.Test262.ThisDynamic.Target.receiver
#print axioms JsProof.Test262.ThisDynamic.Target.answer
#print axioms JsProof.Test262.ThisDynamic.Target.correct
#print axioms JsProof.Test262.ThisDynamic.evaluate
#print axioms JsProof.Test262.ThisDynamic.caller_independent
#print axioms JsProof.Test262.ThisDynamic.Goal
#print axioms JsProof.Test262.ThisDynamic.testValue
#print axioms JsProof.Test262.ThisDynamic.passes
#print axioms JsProof.Test262.ThisDynamic.Task
#print axioms JsProof.Test262.ThisDynamic.Event
#print axioms JsProof.Test262.ThisDynamic.execute
#print axioms JsProof.Test262.ThisDynamic.Observed
#print axioms JsProof.Test262.ThisDynamic.execute_iff
#print axioms JsProof.Test262.ThisDynamic.Observed.exact_source
#print axioms JsProof.Test262.ThisDynamic.Observed.direct_frame
#print axioms JsProof.Test262.ThisDynamic.Observed.indirect_frame
#print axioms JsProof.Test262.ThisDynamic.Observed.constructor
#print axioms JsProof.Test262.ThisDynamic.Observed.callee
#print axioms JsProof.Test262.ThisDynamic.Program
#print axioms JsProof.Test262.ThisDynamic.Program.count
#print axioms JsProof.Test262.ThisDynamic.run
#print axioms JsProof.Test262.ThisDynamic.Runs
#print axioms JsProof.Test262.ThisDynamic.run_iff
#print axioms JsProof.Test262.ThisDynamic.Runs.unique
#print axioms JsProof.Test262.ThisDynamic.Runs.count
#print axioms JsProof.Test262.ThisDynamic.part
#print axioms JsProof.Test262.ThisDynamic.lex
#print axioms JsProof.Test262.ThisDynamic.scanned
#print axioms JsProof.Test262.ThisDynamic.argumentOf
#print axioms JsProof.Test262.ThisDynamic.maker
#print axioms JsProof.Test262.ThisDynamic.evaluated
#print axioms JsProof.Test262.ThisDynamic.alias
#print axioms JsProof.Test262.ThisDynamic.assertion
#print axioms JsProof.Test262.ThisDynamic.close
#print axioms JsProof.Test262.ThisDynamic.Statement
#print axioms JsProof.Test262.ThisDynamic.typeCheck
#print axioms JsProof.Test262.ThisDynamic.captured
#print axioms JsProof.Test262.ThisDynamic.top
#print axioms JsProof.Test262.ThisDynamic.compared
#print axioms JsProof.Test262.ThisDynamic.procedure
#print axioms JsProof.Test262.ThisDynamic.declaration
#print axioms JsProof.Test262.ThisDynamic.operation
#print axioms JsProof.Test262.ThisDynamic.inner
#print axioms JsProof.Test262.ThisDynamic.grouped
#print axioms JsProof.Test262.ThisDynamic.through
#print axioms JsProof.Test262.ThisDynamic.readProgram
#print axioms JsProof.Test262.ThisDynamic.parse
#print axioms JsProof.Test262.ThisDynamic.consumed
#print axioms JsProof.Test262.ThisDynamic.succeeds
#print axioms JsProof.Test262.ThisDynamic.check
#print axioms JsProof.Test262.ThisDynamic.Effects
#print axioms JsProof.Test262.ThisDynamic.succeeds_iff
#print axioms JsProof.Test262.ThisDynamic.check_iff
#print axioms JsProof.Test262.ThisDynamic.Pass
#print axioms JsProof.Test262.ThisDynamic.pass_both
#print axioms JsProof.Test262.ThisDynamic.pass_sloppy
#print axioms JsProof.Test262.ThisDynamic.pass_strict
#print axioms JsProof.Test262.ThisDynamic.replay
#print axioms JsProof.Test262.ThisDynamic.Pass.observes
