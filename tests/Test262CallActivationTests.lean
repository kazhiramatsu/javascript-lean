import Test262CallActivation
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.CallActivation.Tests

def test (s : String) (strict := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds strict p


def dual := "function f1(x,x){return x;}"
def compare (name args value : String) :=
  "if(!(" ++ name ++ "(" ++ args ++ ")===" ++ value ++ ")){throw new Test262Error('bad');}"
def pair (params body args value : String) :=
  "function f1(" ++ params ++ "){" ++ body ++ "}assert.sameValue(f1(" ++ args ++ ")," ++ value ++ ");"
def hoisted := "function f1(x){var x;return x;function x(){return 7;}}"
def aliases := "function f1(a){delete a;return a;}if(f1(9)!==9)throw new Test262Error('del');"
def fresh := "var y;function f(){var x;if(x===undefined){x=0;}else{x=1;}return x;}"
def freshEnd := "if(!(y===0)){throw new Test262Error('local');}"
def recCall := "var y;function f(a){var x;if(a===1)return x;else{if(x===undefined){x=0;}else{x=1;}return f(1);}}y=f(0);"
def recEnd := "if(!(y===undefined)){throw new Test262Error('nested');}"
def bareCall := "var that=(function(){return this;})();if(that!==undefined){throw new Test262Error('bad'+that);}"

example : test (dual ++ compare "f1" "3,8" "8") = true := by kernel_rfl
example : test (dual ++ compare "f1" "3,8" "3") = false := by kernel_rfl
example : test (dual ++ compare "f1" "3,8" "8") true = false := by kernel_rfl
example : test (pair "x,b,a,x" "return x;" "4,2" "undefined") = true := by kernel_rfl
example : test (pair "x,x,x" "return x*x*x;" "7,1,3" "27") = true := by kernel_rfl
example : test (pair "x,x" "return 'p'+x;" "7,2" "'p2'") = true := by kernel_rfl
example : test (pair "a,b,c" "return (b===undefined)&&(c===undefined);" "1" "true") = true := by kernel_rfl
example : test ("function f1(a,b){return (b===undefined);}" ++ compare "f1" "2,7" "false" ++
    "else " ++ compare "f1" "2" "true") true = true := by kernel_rfl
example : test (pair "x" "var x;return x;" "4" "4") true = true := by kernel_rfl
example : test (pair "x" "var x;return typeof x;" "4" "'number'") = true := by kernel_rfl
example : test (pair "" "var x;return typeof x;" "" "'undefined'") = true := by kernel_rfl
example : test (pair "" "return typeof arguments;function arguments(){return 7;}" "" "'function'") = true := by kernel_rfl
example : test (pair "" "return typeof arguments;function arguments(){return 7;}" "" "'function'") true = false := by kernel_rfl
example : test (hoisted ++ "assert.sameValue(f1(9).constructor.prototype,Function.prototype);") = true := by kernel_rfl
example : test (hoisted ++ "assert.sameValue(f1(9),9);") = false := by kernel_rfl
example : test aliases = true := by kernel_rfl
example : test aliases true = false := by kernel_rfl
example : test (fresh ++ "y=f();y=f();" ++ freshEnd) true = true := by kernel_rfl
example : test (fresh ++ "y=f();" ++ freshEnd) = false := by kernel_rfl
example : test (recCall ++ recEnd) = true := by kernel_rfl
example : test (recCall ++ freshEnd) = false := by kernel_rfl
example : test bareCall true = true := by kernel_rfl
example : test bareCall = false := by kernel_rfl
example : test (dual ++ compare "f2" "3,8" "8") = false := by kernel_rfl
example : test (pair "x" "return\nx;" "4" "4") = false := by kernel_rfl
example : test (pair "x" "return x;" "1" "1" ++ "else " ++ compare "f1" "1" "1") = false := by kernel_rfl
example : test (pair "x" "return x;" "4" "4" ++ "f1();") = false := by kernel_rfl
example : test "function f1(x){return x;}" = false := by kernel_rfl
example : test "" = false := by kernel_rfl


end JsProof.Test262.CallActivation.Tests

#print axioms JsProof.Test262.CallActivation.actual
#print axioms JsProof.Test262.CallActivation.parameters
#print axioms JsProof.Test262.CallActivation.latest
#print axioms JsProof.Test262.CallActivation.lookup
#print axioms JsProof.Test262.CallActivation.agrees
#print axioms JsProof.Test262.CallActivation.rightmost
#print axioms JsProof.Test262.CallActivation.missing
#print axioms JsProof.Test262.CallActivation.declareVar
#print axioms JsProof.Test262.CallActivation.untouched
#print axioms JsProof.Test262.CallActivation.initialized
#print axioms JsProof.Test262.CallActivation.openFrame
#print axioms JsProof.Test262.CallActivation.visible
#print axioms JsProof.Test262.CallActivation.remove
#print axioms JsProof.Test262.CallActivation.permanent
#print axioms JsProof.Test262.CallActivation.Expr
#print axioms JsProof.Test262.CallActivation.Code
#print axioms JsProof.Test262.CallActivation.Code.permitted
#print axioms JsProof.Test262.CallActivation.strict_names
#print axioms JsProof.Test262.CallActivation.Activation
#print axioms JsProof.Test262.CallActivation.Code.locals
#print axioms JsProof.Test262.CallActivation.activate
#print axioms JsProof.Test262.CallActivation.get
#print axioms JsProof.Test262.CallActivation.inspect
#print axioms JsProof.Test262.CallActivation.published
#print axioms JsProof.Test262.CallActivation.typeof
#print axioms JsProof.Test262.CallActivation.installed
#print axioms JsProof.Test262.CallActivation.arithmetic
#print axioms JsProof.Test262.CallActivation.after_delete
#print axioms JsProof.Test262.CallActivation.Expected
#print axioms JsProof.Test262.CallActivation.evaluate
#print axioms JsProof.Test262.CallActivation.Check
#print axioms JsProof.Test262.CallActivation.Check.frame
#print axioms JsProof.Test262.CallActivation.Check.observe
#print axioms JsProof.Test262.CallActivation.compare
#print axioms JsProof.Test262.CallActivation.Event
#print axioms JsProof.Test262.CallActivation.invoke
#print axioms JsProof.Test262.CallActivation.Observed
#print axioms JsProof.Test262.CallActivation.invoke_iff
#print axioms JsProof.Test262.CallActivation.calls
#print axioms JsProof.Test262.CallActivation.Called
#print axioms JsProof.Test262.CallActivation.calls_iff
#print axioms JsProof.Test262.CallActivation.Called.at_index
#print axioms JsProof.Test262.CallActivation.tick
#print axioms JsProof.Test262.CallActivation.simple
#print axioms JsProof.Test262.CallActivation.nested
#print axioms JsProof.Test262.CallActivation.first
#print axioms JsProof.Test262.CallActivation.independent
#print axioms JsProof.Test262.CallActivation.Trace
#print axioms JsProof.Test262.CallActivation.sequence
#print axioms JsProof.Test262.CallActivation.recur
#print axioms JsProof.Test262.CallActivation.parentFrame
#print axioms JsProof.Test262.CallActivation.recurse
#print axioms JsProof.Test262.CallActivation.consecutive
#print axioms JsProof.Test262.CallActivation.Scenario
#print axioms JsProof.Test262.CallActivation.Scenario.trace
#print axioms JsProof.Test262.CallActivation.Scenario.desired
#print axioms JsProof.Test262.CallActivation.Scenario.result
#print axioms JsProof.Test262.CallActivation.execution
#print axioms JsProof.Test262.CallActivation.same
#print axioms JsProof.Test262.CallActivation.Program
#print axioms JsProof.Test262.CallActivation.Output
#print axioms JsProof.Test262.CallActivation.run
#print axioms JsProof.Test262.CallActivation.Runs
#print axioms JsProof.Test262.CallActivation.run_iff
#print axioms JsProof.Test262.CallActivation.Runs.unique
#print axioms JsProof.Test262.CallActivation.Runs.declarations
#print axioms JsProof.Test262.CallActivation.Runs.isolated_call
#print axioms JsProof.Test262.CallActivation.lex
#print axioms JsProof.Test262.CallActivation.name
#print axioms JsProof.Test262.CallActivation.number
#print axioms JsProof.Test262.CallActivation.separated
#print axioms JsProof.Test262.CallActivation.arguments
#print axioms JsProof.Test262.CallActivation.shadow
#print axioms JsProof.Test262.CallActivation.inner
#print axioms JsProof.Test262.CallActivation.expression
#print axioms JsProof.Test262.CallActivation.statements
#print axioms JsProof.Test262.CallActivation.code
#print axioms JsProof.Test262.CallActivation.expected
#print axioms JsProof.Test262.CallActivation.throwing
#print axioms JsProof.Test262.CallActivation.Shape
#print axioms JsProof.Test262.CallActivation.begin
#print axioms JsProof.Test262.CallActivation.Shape.token
#print axioms JsProof.Test262.CallActivation.Shape.close
#print axioms JsProof.Test262.CallActivation.clause
#print axioms JsProof.Test262.CallActivation.group
#print axioms JsProof.Test262.CallActivation.declarations
#print axioms JsProof.Test262.CallActivation.assignLocal
#print axioms JsProof.Test262.CallActivation.update
#print axioms JsProof.Test262.CallActivation.sequential
#print axioms JsProof.Test262.CallActivation.recursive
#print axioms JsProof.Test262.CallActivation.repeatCalls
#print axioms JsProof.Test262.CallActivation.bare
#print axioms JsProof.Test262.CallActivation.readProgram
#print axioms JsProof.Test262.CallActivation.parse
#print axioms JsProof.Test262.CallActivation.consumed
#print axioms JsProof.Test262.CallActivation.succeeds
#print axioms JsProof.Test262.CallActivation.check
#print axioms JsProof.Test262.CallActivation.Effects
#print axioms JsProof.Test262.CallActivation.succeeds_iff
#print axioms JsProof.Test262.CallActivation.check_iff
#print axioms JsProof.Test262.CallActivation.Pass
#print axioms JsProof.Test262.CallActivation.pass_both
#print axioms JsProof.Test262.CallActivation.pass_sloppy
#print axioms JsProof.Test262.CallActivation.pass_strict
#print axioms JsProof.Test262.CallActivation.replay
#print axioms JsProof.Test262.CallActivation.Pass.observes
