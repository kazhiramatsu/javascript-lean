import Test262AnnexLabel
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.AnnexLabel.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false

def duo (first second : String) :=
  first ++ "function g(){}\n" ++ second ++ "function f(){}"

theorem reuse : accepted (duo "label1:label:" "label:") = true := by kernel_rfl
theorem duplicate : accepted (duo "label:label:" "label2:") = false := by kernel_rfl

theorem missing : accepted (duo "" "label:") = false := by kernel_rfl
theorem keyword : accepted (duo "if:" "label:") = false := by kernel_rfl
theorem directive : accepted ("'use strict';" ++ duo "label:" "label:") = false := by kernel_rfl
theorem extra : accepted (duo "label:" "label:" ++ "f();") = false := by kernel_rfl
theorem wrong_body :
    accepted "label:function g(){throw 0;}label:function f(){}" = false := by kernel_rfl
theorem strict_banned (src : String) : ¬Pass true src := no_strict src

end JsProof.Test262.AnnexLabel.Tests

#print axioms JsProof.Test262.AnnexLabel.Item
#print axioms JsProof.Test262.AnnexLabel.nest
#print axioms JsProof.Test262.AnnexLabel.top
#print axioms JsProof.Test262.AnnexLabel.hoisted
#print axioms JsProof.Test262.AnnexLabel.absent
#print axioms JsProof.Test262.AnnexLabel.absent_iff
#print axioms JsProof.Test262.AnnexLabel.unique
#print axioms JsProof.Test262.AnnexLabel.unique_iff
#print axioms JsProof.Test262.AnnexLabel.evaluate
#print axioms JsProof.Test262.AnnexLabel.evaluated
#print axioms JsProof.Test262.AnnexLabel.sequenced
#print axioms JsProof.Test262.AnnexLabel.Realm
#print axioms JsProof.Test262.AnnexLabel.install
#print axioms JsProof.Test262.AnnexLabel.instantiate
#print axioms JsProof.Test262.AnnexLabel.Instantiated
#print axioms JsProof.Test262.AnnexLabel.instantiate_iff
#print axioms JsProof.Test262.AnnexLabel.Bound
#print axioms JsProof.Test262.AnnexLabel.first
#print axioms JsProof.Test262.AnnexLabel.ready
#print axioms JsProof.Test262.AnnexLabel.installed
#print axioms JsProof.Test262.AnnexLabel.base
#print axioms JsProof.Test262.AnnexLabel.metadata
#print axioms JsProof.Test262.AnnexLabel.Program
#print axioms JsProof.Test262.AnnexLabel.vars
#print axioms JsProof.Test262.AnnexLabel.execute
#print axioms JsProof.Test262.AnnexLabel.executed
#print axioms JsProof.Test262.AnnexLabel.check
#print axioms JsProof.Test262.AnnexLabel.Observed
#print axioms JsProof.Test262.AnnexLabel.check_iff
#print axioms JsProof.Test262.AnnexLabel.allowed
#print axioms JsProof.Test262.AnnexLabel.labels
#print axioms JsProof.Test262.AnnexLabel.item
#print axioms JsProof.Test262.AnnexLabel.parse
#print axioms JsProof.Test262.AnnexLabel.lex
#print axioms JsProof.Test262.AnnexLabel.Pass
#print axioms JsProof.Test262.AnnexLabel.pass_sloppy
#print axioms JsProof.Test262.AnnexLabel.replay
#print axioms JsProof.Test262.AnnexLabel.no_strict
#print axioms JsProof.Test262.AnnexLabel.Tests.reuse
#print axioms JsProof.Test262.AnnexLabel.Tests.duplicate
#print axioms JsProof.Test262.AnnexLabel.Tests.missing
#print axioms JsProof.Test262.AnnexLabel.Tests.keyword
#print axioms JsProof.Test262.AnnexLabel.Tests.directive
#print axioms JsProof.Test262.AnnexLabel.Tests.extra
#print axioms JsProof.Test262.AnnexLabel.Tests.wrong_body
#print axioms JsProof.Test262.AnnexLabel.Tests.strict_banned
