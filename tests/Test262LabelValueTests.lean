import Test262LabelAwait
import Test262LabelYield
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.LabelValue.Tests

def accepts (f : Family) (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse f.name ts with
    | some task => check f task
    | none => false
  | .error _ => false

example : accepts .awaiting "\\u0061wait: 52;" = true := by kernel_rfl
example : accepts .yielding "yi\\u{65}ld: 3;" = true := by kernel_rfl
example : accepts .awaiting "await: 0;" = true := by kernel_rfl
example : accepts .yielding "yield: 32;" = true := by kernel_rfl
example : accepts .yielding "yieldz: 0;" = false := by kernel_rfl
example : accepts .yielding "yield \\u003a 0;" = false := by kernel_rfl
example : accepts .awaiting "aw\\u0061itMore: 2;" = false := by kernel_rfl
example : accepts .awaiting "aw\\u{110000}it: 2;" = false := by kernel_rfl
example : accepts .awaiting "aw/**/ait: 1;" = false := by kernel_rfl
example : accepts .awaiting "await: 1; 4;" = false := by kernel_rfl
example : accepts .awaiting "yield: 2;" = false := by kernel_rfl
example : accepts .yielding "await: 5;" = false := by kernel_rfl
example : accepts .yielding "'use strict'; yield: 4;" = false := by kernel_rfl
example : ¬Allowed {strict := true} ⟨"yield",true,2⟩ :=
  fun hit => by cases ((script_yield true true 2).mp hit)
example : ¬Allowed {strict := false,isModule := true} ⟨"await",true,2⟩ :=
  no_module rfl (.inl rfl)
example : ¬Allowed {strict := false,yieldParam := true} ⟨"yield",true,2⟩ :=
  no_parameter (.inr ⟨rfl,rfl⟩)

end JsProof.Test262.LabelValue.Tests

#print axioms JsProof.Test262.LabelValue.Tokens
#print axioms JsProof.Test262.LabelValue.decode
#print axioms JsProof.Test262.LabelValue.lex
#print axioms JsProof.Test262.LabelValue.scanned
#print axioms JsProof.Test262.LabelValue.Program
#print axioms JsProof.Test262.LabelValue.parse
#print axioms JsProof.Test262.LabelValue.named
#print axioms JsProof.Test262.LabelValue.Family
#print axioms JsProof.Test262.LabelValue.Family.name
#print axioms JsProof.Test262.LabelValue.Context
#print axioms JsProof.Test262.LabelValue.Program.requirement
#print axioms JsProof.Test262.LabelValue.Allowed
#print axioms JsProof.Test262.LabelValue.spelling
#print axioms JsProof.Test262.LabelValue.script_await
#print axioms JsProof.Test262.LabelValue.script_yield
#print axioms JsProof.Test262.LabelValue.no_module
#print axioms JsProof.Test262.LabelValue.no_parameter
#print axioms JsProof.Test262.LabelValue.act
#print axioms JsProof.Test262.LabelValue.evaluated
#print axioms JsProof.Test262.LabelValue.prefix_value
#print axioms JsProof.Test262.LabelValue.supports
#print axioms JsProof.Test262.LabelValue.check
#print axioms JsProof.Test262.LabelValue.Observed
#print axioms JsProof.Test262.LabelValue.check_iff
#print axioms JsProof.Test262.LabelValue.scan_label
#print axioms JsProof.Test262.LabelAwait.Program
#print axioms JsProof.Test262.LabelAwait.lex
#print axioms JsProof.Test262.LabelAwait.parse
#print axioms JsProof.Test262.LabelAwait.check
#print axioms JsProof.Test262.LabelAwait.Observed
#print axioms JsProof.Test262.LabelAwait.check_iff
#print axioms JsProof.Test262.LabelAwait.Pass
#print axioms JsProof.Test262.LabelAwait.pass_both
#print axioms JsProof.Test262.LabelAwait.replay
#print axioms JsProof.Test262.LabelAwait.Pass.allowed
#print axioms JsProof.Test262.LabelYield.Program
#print axioms JsProof.Test262.LabelYield.lex
#print axioms JsProof.Test262.LabelYield.parse
#print axioms JsProof.Test262.LabelYield.check
#print axioms JsProof.Test262.LabelYield.Observed
#print axioms JsProof.Test262.LabelYield.check_iff
#print axioms JsProof.Test262.LabelYield.Pass
#print axioms JsProof.Test262.LabelYield.pass_sloppy
#print axioms JsProof.Test262.LabelYield.replay
#print axioms JsProof.Test262.LabelYield.no_strict
#print axioms JsProof.Test262.LabelYield.Pass.allowed
