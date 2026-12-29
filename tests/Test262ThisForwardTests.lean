import Test262ThisForward
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ThisForward.Tests

def test (s : String) (strict := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds strict p

def strictTarget := "function f(){'use strict';return this===undefined;};"
def globalTarget := "var global=this;function f(){return this===global};"
def objectTarget := "var o={};function f(){return this===o;};"
def indirect (call : String) :=
  "assert((function(){'use strict';return " ++ call ++ ";})());"
def branch (cond : String) := "if(! (" ++ cond ++ ")){throw 'failed';}"

example : test (strictTarget ++ "assert(f.apply());") = true := by kernel_rfl
example : test (strictTarget ++ "assert(f.call(undefined));") true = true := by kernel_rfl
example : test (strictTarget ++ "assert(f.call(null));") = false := by kernel_rfl
example : test (strictTarget ++ "assert(f.bind()(),'bound');") = true := by kernel_rfl
example : test (strictTarget ++ "assert(f.bind());") = false := by kernel_rfl
example : test (strictTarget ++ "assert(f.apply(undefined,{}));") = false := by kernel_rfl
example : test (strictTarget ++ branch "f.bind(undefined)()") true = true := by kernel_rfl
example : test (strictTarget ++ "function foo(){return f();}assert(foo());") = true := by kernel_rfl
example : test (strictTarget ++ "function foo(){return f();}assert(f());") = false := by kernel_rfl
example : test (strictTarget ++ "assert(f.call(o));") = false := by kernel_rfl
example : test (strictTarget ++ "assert(f.call());x();") = false := by kernel_rfl
example : test (globalTarget ++ indirect "f.apply(null)") = true := by kernel_rfl
example : test (globalTarget ++ indirect "f.apply(null)") true = false := by kernel_rfl
example : test (globalTarget ++ indirect "f.call()") = true := by kernel_rfl
example : test (globalTarget ++ indirect "f.bind(undefined)()") = true := by kernel_rfl
example : test (globalTarget ++ indirect "f.call(global)") true = true := by kernel_rfl
example : test (objectTarget ++ indirect "f.bind(o)()") true = true := by kernel_rfl
example : test (objectTarget ++ indirect "f.call(this)") = false := by kernel_rfl

def original := "function f(){return this;};"
example : test (original ++ "assert.sameValue(f.apply(this),this);") true = true := by kernel_rfl
example : test (original ++ "if(f.bind(this)()!==this){throw 'lost';}") = true := by kernel_rfl
example : test (original ++ "if(f.call()!==this){throw 'lost';}") true = false := by kernel_rfl
example : test (original ++ "assert(f.call(this));") = false := by kernel_rfl
example : test (original ++ branch "f.call(this)") = true := by kernel_rfl
example : test (original ++ "if(!f.call(this)){throw\n 'lost';}") = false := by kernel_rfl
example : test "function f(){'use\\x20strict';return this;};assert.sameValue(f(),undefined);" = false := by kernel_rfl
example : test "function f(){return/*\n*/this;};assert.sameValue(f(),this);" = false := by kernel_rfl
example : test "function f(){return this!==undefined;};function foo(){'use strict';return f();}assert(foo());" = true := by kernel_rfl
example : test "function f(){return this!==undefined;};if(! ((function(){'use strict';return f.apply();})())){throw 'bad';}" = true := by kernel_rfl


end JsProof.Test262.ThisForward.Tests

#print axioms JsProof.Test262.ThisForward.Method
#print axioms JsProof.Test262.ThisForward.root
#print axioms JsProof.Test262.ThisForward.active
#print axioms JsProof.Test262.ThisForward.Frame
#print axioms JsProof.Test262.ThisForward.bind
#print axioms JsProof.Test262.ThisForward.dispatch
#print axioms JsProof.Test262.ThisForward.all_routes
#print axioms JsProof.Test262.ThisForward.prior_receiver
#print axioms JsProof.Test262.ThisForward.dispatch_iff
#print axioms JsProof.Test262.ThisForward.Frame.unique
#print axioms JsProof.Test262.ThisForward.literal
#print axioms JsProof.Test262.ThisForward.object
#print axioms JsProof.Test262.ThisForward.nullish
#print axioms JsProof.Test262.ThisForward.boxed
#print axioms JsProof.Test262.ThisForward.contrast
#print axioms JsProof.Test262.ThisForward.Seed
#print axioms JsProof.Test262.ThisForward.Scope
#print axioms JsProof.Test262.ThisForward.setup
#print axioms JsProof.Test262.ThisForward.distinct
#print axioms JsProof.Test262.ThisForward.Position
#print axioms JsProof.Test262.ThisForward.value
#print axioms JsProof.Test262.ThisForward.Return
#print axioms JsProof.Test262.ThisForward.Return.eval
#print axioms JsProof.Test262.ThisForward.Site
#print axioms JsProof.Test262.ThisForward.Site.mode
#print axioms JsProof.Test262.ThisForward.origin
#print axioms JsProof.Test262.ThisForward.Site.self
#print axioms JsProof.Test262.ThisForward.entered
#print axioms JsProof.Test262.ThisForward.Request
#print axioms JsProof.Test262.ThisForward.supplied
#print axioms JsProof.Test262.ThisForward.Probe
#print axioms JsProof.Test262.ThisForward.compare
#print axioms JsProof.Test262.ThisForward.accepts
#print axioms JsProof.Test262.ThisForward.compare_iff
#print axioms JsProof.Test262.ThisForward.Program
#print axioms JsProof.Test262.ThisForward.Program.effective
#print axioms JsProof.Test262.ThisForward.ResultFrame
#print axioms JsProof.Test262.ThisForward.run
#print axioms JsProof.Test262.ThisForward.Runs
#print axioms JsProof.Test262.ThisForward.run_iff
#print axioms JsProof.Test262.ThisForward.Runs.unique
#print axioms JsProof.Test262.ThisForward.Runs.exact_frame
#print axioms JsProof.Test262.ThisForward.Runs.substituted
#print axioms JsProof.Test262.ThisForward.Runs.preserved
#print axioms JsProof.Test262.ThisForward.Runs.across_callers
#print axioms JsProof.Test262.ThisForward.Runs.checked_true
#print axioms JsProof.Test262.ThisForward.Reader
#print axioms JsProof.Test262.ThisForward.lex
#print axioms JsProof.Test262.ThisForward.unescaped
#print axioms JsProof.Test262.ThisForward.directive
#print axioms JsProof.Test262.ThisForward.position
#print axioms JsProof.Test262.ThisForward.seed
#print axioms JsProof.Test262.ThisForward.predicate
#print axioms JsProof.Test262.ThisForward.endFunction
#print axioms JsProof.Test262.ThisForward.targetBody
#print axioms JsProof.Test262.ThisForward.method
#print axioms JsProof.Test262.ThisForward.single
#print axioms JsProof.Test262.ThisForward.invocation
#print axioms JsProof.Test262.ThisForward.wrapper
#print axioms JsProof.Test262.ThisForward.Caller
#print axioms JsProof.Test262.ThisForward.holder
#print axioms JsProof.Test262.ThisForward.callSite
#print axioms JsProof.Test262.ThisForward.grouped
#print axioms JsProof.Test262.ThisForward.optionalMessage
#print axioms JsProof.Test262.ThisForward.finishIf
#print axioms JsProof.Test262.ThisForward.observe
#print axioms JsProof.Test262.ThisForward.readProgram
#print axioms JsProof.Test262.ThisForward.parse
#print axioms JsProof.Test262.ThisForward.consumed
#print axioms JsProof.Test262.ThisForward.succeeds
#print axioms JsProof.Test262.ThisForward.check
#print axioms JsProof.Test262.ThisForward.Effects
#print axioms JsProof.Test262.ThisForward.succeeds_iff
#print axioms JsProof.Test262.ThisForward.check_iff
#print axioms JsProof.Test262.ThisForward.Pass
#print axioms JsProof.Test262.ThisForward.pass_both
#print axioms JsProof.Test262.ThisForward.pass_sloppy
#print axioms JsProof.Test262.ThisForward.pass_strict
#print axioms JsProof.Test262.ThisForward.replay
#print axioms JsProof.Test262.ThisForward.Pass.observes
