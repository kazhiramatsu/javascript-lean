import Test262ActivationScope
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ActivationScope.Tests

def test (s : String) (strict := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds strict p


def check (x : String) := "assert.sameValue(" ++ x ++ ".constructor,ReferenceError);"
def monitor (x : String) := "try{f;}catch(exception){" ++ x ++ "=exception;}"
def wrapped (stmt : String) := "var err1,err2;(function(){" ++ monitor "err1" ++ stmt ++
  monitor "err2" ++ "}());" ++ check "err1" ++ check "err2"
def fn := "function f(){}"
def computed := "evalInComputedPropertyKey"
def fallback := "evalInPropertyInitializer"
def setup (name formal want : String) :=
  "var x='first';function " ++ name ++ "({" ++ formal ++ "}){assert.sameValue(x,'" ++ want ++ "');}" ++ name ++ "({});"
def arg := "eval(\"var x='later'\")"
def useKey (s : String) := "[" ++ s ++ "]:ignored"
def defaulted (s : String) := "a:ignored=" ++ s

example : test (wrapped ("{" ++ fn ++ "}")) true = true := by kernel_rfl
example : test (wrapped ("switch(1){case 1:" ++ fn ++ "}")) true = true := by kernel_rfl
example : test (wrapped ("switch(1){default:" ++ fn ++ "}")) true = true := by kernel_rfl
example : test (wrapped ("{" ++ fn ++ "}")) = false := by kernel_rfl
example : test (wrapped ("if(true)" ++ fn)) true = false := by kernel_rfl
example : test (wrapped ("switch(1){case 2:" ++ fn ++ "}")) true = false := by kernel_rfl
example : test (wrapped ("{" ++ fn ++ "}var f;")) true = false := by kernel_rfl
example : test (wrapped ("{" ++ fn ++ "}") ++ "f();") true = false := by kernel_rfl
example : test (setup computed (useKey arg) "later") = true := by kernel_rfl
example : test (setup fallback (defaulted arg) "later") = true := by kernel_rfl
example : test (setup computed (useKey arg) "later") true = false := by kernel_rfl
example : test (setup fallback (defaulted arg) "later") true = false := by kernel_rfl
example : test (setup computed (useKey arg) "first") true = true := by kernel_rfl
example : test (setup fallback (defaulted arg) "first") true = true := by kernel_rfl
example : test (setup computed (useKey "eval(\"var x='after';\")") "after") = true := by kernel_rfl
example : test (setup computed (useKey "eval(\"var x='later';x\")") "later") = false := by kernel_rfl
example : test (setup computed (useKey "eval(\"var ignored='later'\")") "later") = false := by kernel_rfl
example : test (setup fallback (defaulted "eval(\"var arguments='later'\")") "later") = false := by kernel_rfl
example : test (setup fallback (useKey arg) "later") = false := by kernel_rfl
example : test (setup computed (useKey "(0,eval)(\"var x='later'\")") "later") = false := by kernel_rfl
example : test (setup computed (useKey arg) "later" ++ "x;") = false := by kernel_rfl


end JsProof.Test262.ActivationScope.Tests

#print axioms JsProof.Test262.ActivationScope.Branch
#print axioms JsProof.Test262.ActivationScope.Branch.form
#print axioms JsProof.Test262.ActivationScope.selected
#print axioms JsProof.Test262.ActivationScope.initial
#print axioms JsProof.Test262.ActivationScope.resolve
#print axioms JsProof.Test262.ActivationScope.attempt
#print axioms JsProof.Test262.ActivationScope.caught
#print axioms JsProof.Test262.ActivationScope.unbound
#print axioms JsProof.Test262.ActivationScope.shadows
#print axioms JsProof.Test262.ActivationScope.Trial
#print axioms JsProof.Test262.ActivationScope.execute
#print axioms JsProof.Test262.ActivationScope.first
#print axioms JsProof.Test262.ActivationScope.created
#print axioms JsProof.Test262.ActivationScope.last
#print axioms JsProof.Test262.ActivationScope.trace
#print axioms JsProof.Test262.ActivationScope.exact_trace
#print axioms JsProof.Test262.ActivationScope.observed
#print axioms JsProof.Test262.ActivationScope.reference_errors
#print axioms JsProof.Test262.ActivationScope.closure_only
#print axioms JsProof.Test262.ActivationScope.strictBlock
#print axioms JsProof.Test262.ActivationScope.block_iff
#print axioms JsProof.Test262.ActivationScope.Position
#print axioms JsProof.Test262.ActivationScope.Request
#print axioms JsProof.Test262.ActivationScope.inner
#print axioms JsProof.Test262.ActivationScope.decode
#print axioms JsProof.Test262.ActivationScope.source
#print axioms JsProof.Test262.ActivationScope.interval
#print axioms JsProof.Test262.ActivationScope.conflict
#print axioms JsProof.Test262.ActivationScope.text
#print axioms JsProof.Test262.ActivationScope.caller
#print axioms JsProof.Test262.ActivationScope.transfer
#print axioms JsProof.Test262.ActivationScope.transferred
#print axioms JsProof.Test262.ActivationScope.literal
#print axioms JsProof.Test262.ActivationScope.field
#print axioms JsProof.Test262.ActivationScope.lookup_order
#print axioms JsProof.Test262.ActivationScope.Action
#print axioms JsProof.Test262.ActivationScope.Transfer
#print axioms JsProof.Test262.ActivationScope.prepare
#print axioms JsProof.Test262.ActivationScope.Position.order
#print axioms JsProof.Test262.ActivationScope.expected
#print axioms JsProof.Test262.ActivationScope.ordering
#print axioms JsProof.Test262.ActivationScope.isolation
#print axioms JsProof.Test262.ActivationScope.skip_default
#print axioms JsProof.Test262.ActivationScope.Program
#print axioms JsProof.Test262.ActivationScope.Output
#print axioms JsProof.Test262.ActivationScope.run
#print axioms JsProof.Test262.ActivationScope.Runs
#print axioms JsProof.Test262.ActivationScope.run_iff
#print axioms JsProof.Test262.ActivationScope.Runs.unique
#print axioms JsProof.Test262.ActivationScope.Runs.parameter_effect
#print axioms JsProof.Test262.ActivationScope.Runs.block_effect
#print axioms JsProof.Test262.ActivationScope.lex
#print axioms JsProof.Test262.ActivationScope.ctor
#print axioms JsProof.Test262.ActivationScope.block
#print axioms JsProof.Test262.ActivationScope.Position.name
#print axioms JsProof.Test262.ActivationScope.opener
#print axioms JsProof.Test262.ActivationScope.target
#print axioms JsProof.Test262.ActivationScope.parameters
#print axioms JsProof.Test262.ActivationScope.readProgram
#print axioms JsProof.Test262.ActivationScope.parse
#print axioms JsProof.Test262.ActivationScope.consumed
#print axioms JsProof.Test262.ActivationScope.succeeds
#print axioms JsProof.Test262.ActivationScope.check
#print axioms JsProof.Test262.ActivationScope.Effects
#print axioms JsProof.Test262.ActivationScope.succeeds_iff
#print axioms JsProof.Test262.ActivationScope.check_iff
#print axioms JsProof.Test262.ActivationScope.Pass
#print axioms JsProof.Test262.ActivationScope.pass_both
#print axioms JsProof.Test262.ActivationScope.pass_sloppy
#print axioms JsProof.Test262.ActivationScope.pass_strict
#print axioms JsProof.Test262.ActivationScope.replay
#print axioms JsProof.Test262.ActivationScope.Pass.observes
