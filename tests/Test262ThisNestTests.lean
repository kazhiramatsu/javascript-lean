import Test262ThisNest
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ThisNest.Tests

def test (s : String) (strict := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds strict p


def leaf := "function f(){return typeof this;}"
def explicit := "function f(){'use strict';return typeof this;}"
def varLeaf := "var f=function(){return typeof this;}"
def inlineCall := "(function(){return typeof this;})()"
def verify := "assert.sameValue(f(),'undefined','call');"
def outer := "assert.sameValue(typeof this,'undefined');"
def result := "return (f()==='undefined')&&((typeof this)==='undefined');"
def global := "var global=this;"
def globalResult := "return (f()==='undefined')&&(this===global);"
def wrap (decl right : String) := "function f1(){" ++ decl ++ right ++ "}assert(f1());"

example : test (leaf ++ verify) true = true := by kernel_rfl
example : test (leaf ++ verify) false = false := by kernel_rfl
example : test (explicit ++ verify) = true := by kernel_rfl
example : test (varLeaf ++ verify) true = false := by kernel_rfl
example : test (varLeaf ++ "/*\n*/" ++ verify) true = true := by kernel_rfl
example : test (varLeaf ++ "\nif(f()!=='undefined'){throw 'fail';}") true = true := by kernel_rfl
example : test ("if(" ++ inlineCall ++ "!=='undefined'){throw 'fail';}") true = true := by kernel_rfl
example : test ("assert.sameValue(" ++ inlineCall ++ ",'undefined');") true = true := by kernel_rfl
example : test (wrap leaf result) true = true := by kernel_rfl
example : test (wrap leaf result) = false := by kernel_rfl
example : test (wrap ("'use strict';" ++ varLeaf ++ "\n") result) = true := by kernel_rfl
example : test (global ++ wrap explicit globalResult) = true := by kernel_rfl
example : test (global ++ wrap explicit globalResult) true = false := by kernel_rfl
example : test (global ++ wrap leaf globalResult) = false := by kernel_rfl
example : test (wrap explicit globalResult) = false := by kernel_rfl
example : test (wrap explicit result) = false := by kernel_rfl
example : test ("var f1=function(){" ++ leaf ++ result ++ "}\nif(!f1()){throw 'bad';}") true = true := by kernel_rfl
example : test ("var f1=function(){" ++ leaf ++ result ++ "}if(!f1()){throw 'bad';}") true = false := by kernel_rfl
example : test ("(function(){'use strict';" ++ varLeaf ++ "\n" ++ verify ++ outer ++ "})();") = true := by kernel_rfl
example : test ("(function(){" ++ leaf ++ verify ++ outer ++ "})();") true = true := by kernel_rfl
example : test (global ++ "(function(){" ++ explicit ++ verify ++ "assert.sameValue(this,global);})();") = true := by kernel_rfl
example : test ("if(! ((function(){'use strict';return (" ++ inlineCall ++
    "==='undefined')&&((typeof this)==='undefined');})())){throw 'bad';}") = true := by kernel_rfl
example : test ("function f(){return\n typeof this;}" ++ verify) true = false := by kernel_rfl
example : test ("function f(){'use\\x20strict';return typeof this;}" ++ verify) = false := by kernel_rfl
example : test (explicit ++ verify ++ "f();") = false := by kernel_rfl

example : effective false [⟨.declaration,false⟩,⟨.assigned,true⟩,⟨.immediate,false⟩] = true := by kernel_rfl
example : effective false [⟨.assigned,false⟩,⟨.declaration,false⟩] = false := by kernel_rfl


end JsProof.Test262.ThisNest.Tests

#print axioms JsProof.Test262.ThisNest.Form
#print axioms JsProof.Test262.ThisNest.Closure
#print axioms JsProof.Test262.ThisNest.Closure.mode
#print axioms JsProof.Test262.ThisNest.effective
#print axioms JsProof.Test262.ThisNest.inherited
#print axioms JsProof.Test262.ThisNest.strict_iff
#print axioms JsProof.Test262.ThisNest.append
#print axioms JsProof.Test262.ThisNest.bare
#print axioms JsProof.Test262.ThisNest.entered
#print axioms JsProof.Test262.ThisNest.classified
#print axioms JsProof.Test262.ThisNest.tag
#print axioms JsProof.Test262.ThisNest.absent_iff
#print axioms JsProof.Test262.ThisNest.unchanged
#print axioms JsProof.Test262.ThisNest.Predicate
#print axioms JsProof.Test262.ThisNest.Predicate.applies
#print axioms JsProof.Test262.ThisNest.Predicate.operand
#print axioms JsProof.Test262.ThisNest.Predicate.desired
#print axioms JsProof.Test262.ThisNest.Predicate.mode
#print axioms JsProof.Test262.ThisNest.tests
#print axioms JsProof.Test262.ThisNest.Finish
#print axioms JsProof.Test262.ThisNest.End
#print axioms JsProof.Test262.ThisNest.Events
#print axioms JsProof.Test262.ThisNest.compare
#print axioms JsProof.Test262.ThisNest.condition
#print axioms JsProof.Test262.ThisNest.checkOne
#print axioms JsProof.Test262.ThisNest.combination
#print axioms JsProof.Test262.ThisNest.comparisons
#print axioms JsProof.Test262.ThisNest.observe
#print axioms JsProof.Test262.ThisNest.short_circuit
#print axioms JsProof.Test262.ThisNest.continues
#print axioms JsProof.Test262.ThisNest.first
#print axioms JsProof.Test262.ThisNest.both
#print axioms JsProof.Test262.ThisNest.Finish.count
#print axioms JsProof.Test262.ThisNest.counts
#print axioms JsProof.Test262.ThisNest.Program
#print axioms JsProof.Test262.ThisNest.Program.path
#print axioms JsProof.Test262.ThisNest.Program.expected
#print axioms JsProof.Test262.ThisNest.Program.count
#print axioms JsProof.Test262.ThisNest.execute
#print axioms JsProof.Test262.ThisNest.result
#print axioms JsProof.Test262.ThisNest.deterministic
#print axioms JsProof.Test262.ThisNest.agrees
#print axioms JsProof.Test262.ThisNest.run
#print axioms JsProof.Test262.ThisNest.Runs
#print axioms JsProof.Test262.ThisNest.run_iff
#print axioms JsProof.Test262.ThisNest.runs_iff
#print axioms JsProof.Test262.ThisNest.Runs.frame
#print axioms JsProof.Test262.ThisNest.Runs.observed
#print axioms JsProof.Test262.ThisNest.lex
#print axioms JsProof.Test262.ThisNest.absent
#print axioms JsProof.Test262.ThisNest.same
#print axioms JsProof.Test262.ThisNest.startNamed
#print axioms JsProof.Test262.ThisNest.body
#print axioms JsProof.Test262.ThisNest.named
#print axioms JsProof.Test262.ThisNest.immediate
#print axioms JsProof.Test262.ThisNest.close
#print axioms JsProof.Test262.ThisNest.typeBody
#print axioms JsProof.Test262.ThisNest.definition
#print axioms JsProof.Test262.ThisNest.call
#print axioms JsProof.Test262.ThisNest.assertInner
#print axioms JsProof.Test262.ThisNest.single
#print axioms JsProof.Test262.ThisNest.alias
#print axioms JsProof.Test262.ThisNest.second
#print axioms JsProof.Test262.ThisNest.assertion
#print axioms JsProof.Test262.ThisNest.andReturn
#print axioms JsProof.Test262.ThisNest.two
#print axioms JsProof.Test262.ThisNest.viaGuard
#print axioms JsProof.Test262.ThisNest.viaName
#print axioms JsProof.Test262.ThisNest.readProgram
#print axioms JsProof.Test262.ThisNest.parse
#print axioms JsProof.Test262.ThisNest.consumed
#print axioms JsProof.Test262.ThisNest.succeeds
#print axioms JsProof.Test262.ThisNest.check
#print axioms JsProof.Test262.ThisNest.Effects
#print axioms JsProof.Test262.ThisNest.succeeds_iff
#print axioms JsProof.Test262.ThisNest.check_iff
#print axioms JsProof.Test262.ThisNest.Pass
#print axioms JsProof.Test262.ThisNest.pass_both
#print axioms JsProof.Test262.ThisNest.pass_sloppy
#print axioms JsProof.Test262.ThisNest.pass_strict
#print axioms JsProof.Test262.ThisNest.replay
#print axioms JsProof.Test262.ThisNest.Pass.observes
#print axioms JsProof.Test262.ThisNest.succeeds_exactly
