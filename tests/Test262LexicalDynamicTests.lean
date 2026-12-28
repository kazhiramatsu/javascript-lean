import Test262LexicalDynamic
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.LexicalDynamic.Tests

def accepted (mode : Mode) (src : String) : Bool :=
  match AsyncFromSync.lexAll src with
  | .ok ts => match read mode ts with
    | some task => check task
    | none => false
  | .error _ => false


theorem invoke_sloppy_body :
    accepted .strict "var f=Function('arguments=37;');f();" = true := by kernel_rfl

theorem strict_nested :
    accepted .both "var indirectEval=eval;assert.throws(SyntaxError,function(){indirectEval(\"'use strict';var eval;\");});" = true := by kernel_rfl

theorem eval_alias :
    accepted .both "var s=eval;s('arguments=0;');" = true := by kernel_rfl

theorem outer_mode :
    accepted .strict "var s=eval;s('arguments=0;');" = false := by kernel_rfl

theorem untouched :
    accepted .both "Function('var arguments;');" = true := by kernel_rfl

theorem direct_local :
    accepted .direct "function testcase(){eval('var arguments;');} testcase();" = true := by kernel_rfl

theorem declaration :
    accepted .names "var eval;" = true := by kernel_rfl

theorem invalid_strict_binding :
    accepted .strict "var eval;" = false := by kernel_rfl

theorem missing_directive :
    accepted .both "var indirectEval=eval;assert.throws(SyntaxError,function(){indirectEval('var arguments;');});" = false := by kernel_rfl

theorem escaped_directive :
    accepted .both "var indirectEval=eval;assert.throws(SyntaxError,function(){indirectEval(\"'use\\\\x20strict';var eval;\");});" = false := by kernel_rfl

theorem unsupported_syntax :
    accepted .both "var indirectEval=eval;assert.throws(SyntaxError,function(){indirectEval(\"'use strict'; var ;\");});" = false := by kernel_rfl

theorem non_intrinsic :
    accepted .both "var s=Function;s('var eval;');" = false := by kernel_rfl

theorem extra_statement :
    accepted .both "var s=eval;s('var arguments;eval=7;');" = false := by kernel_rfl

theorem wrong_receiver :
    accepted .direct "function testcase(){(0,eval)('var arguments;');}testcase();" = false := by kernel_rfl

theorem no_empty_assertion :
    accepted .both "var indirectEval=eval;assert.throws(SyntaxError,function(){});" = false := by kernel_rfl

theorem missing_invocation :
    accepted .strict "var f=Function('arguments=9;');" = false := by kernel_rfl

theorem strict_inner :
    accepted .strict "var f=Function(\"'use strict';eval=42;\");f();" = false := by kernel_rfl

theorem body_skipped :
    accepted .names "function f(){var arguments;}f();" = false := by kernel_rfl

theorem value_after_call :
    run true (.called .evaluator 42) =
      some ⟨.undef,⟨(named "f" created).put (GeneratorMeta.key "eval")
        (.data (GeneratorMeta.num 42) true false true),some mapped⟩,some (callable "anonymous"),0⟩ :=
  by kernel_rfl

end JsProof.Test262.LexicalDynamic.Tests

#print axioms JsProof.Test262.LexicalDynamic.Restricted
#print axioms JsProof.Test262.LexicalDynamic.Restricted.name
#print axioms JsProof.Test262.LexicalDynamic.Restricted.read
#print axioms JsProof.Test262.LexicalDynamic.restricted
#print axioms JsProof.Test262.LexicalDynamic.Statement
#print axioms JsProof.Test262.LexicalDynamic.Statement.target
#print axioms JsProof.Test262.LexicalDynamic.intrinsic
#print axioms JsProof.Test262.LexicalDynamic.created
#print axioms JsProof.Test262.LexicalDynamic.mapped
#print axioms JsProof.Test262.LexicalDynamic.freshRealm
#print axioms JsProof.Test262.LexicalDynamic.declare
#print axioms JsProof.Test262.LexicalDynamic.declare_existing
#print axioms JsProof.Test262.LexicalDynamic.declare_new
#print axioms JsProof.Test262.LexicalDynamic.put
#print axioms JsProof.Test262.LexicalDynamic.assign_preserves
#print axioms JsProof.Test262.LexicalDynamic.assign_new
#print axioms JsProof.Test262.LexicalDynamic.Frame
#print axioms JsProof.Test262.LexicalDynamic.localName
#print axioms JsProof.Test262.LexicalDynamic.bindVar
#print axioms JsProof.Test262.LexicalDynamic.setValue
#print axioms JsProof.Test262.LexicalDynamic.local_var
#print axioms JsProof.Test262.LexicalDynamic.local_write
#print axioms JsProof.Test262.LexicalDynamic.global_eval
#print axioms JsProof.Test262.LexicalDynamic.Kind
#print axioms JsProof.Test262.LexicalDynamic.Body
#print axioms JsProof.Test262.LexicalDynamic.strictCode
#print axioms JsProof.Test262.LexicalDynamic.early
#print axioms JsProof.Test262.LexicalDynamic.early_iff
#print axioms JsProof.Test262.LexicalDynamic.independent
#print axioms JsProof.Test262.LexicalDynamic.strict_declaration
#print axioms JsProof.Test262.LexicalDynamic.place
#print axioms JsProof.Test262.LexicalDynamic.no_intervening
#print axioms JsProof.Test262.LexicalDynamic.step
#print axioms JsProof.Test262.LexicalDynamic.Step
#print axioms JsProof.Test262.LexicalDynamic.step_iff
#print axioms JsProof.Test262.LexicalDynamic.Answer
#print axioms JsProof.Test262.LexicalDynamic.perform
#print axioms JsProof.Test262.LexicalDynamic.Performed
#print axioms JsProof.Test262.LexicalDynamic.perform_iff
#print axioms JsProof.Test262.LexicalDynamic.rejected
#print axioms JsProof.Test262.LexicalDynamic.direct_arguments
#print axioms JsProof.Test262.LexicalDynamic.indirect_arguments
#print axioms JsProof.Test262.LexicalDynamic.callable
#print axioms JsProof.Test262.LexicalDynamic.Generated
#print axioms JsProof.Test262.LexicalDynamic.construct
#print axioms JsProof.Test262.LexicalDynamic.construct_iff
#print axioms JsProof.Test262.LexicalDynamic.metadata
#print axioms JsProof.Test262.LexicalDynamic.dynamicBody
#print axioms JsProof.Test262.LexicalDynamic.invoke
#print axioms JsProof.Test262.LexicalDynamic.invoke_iff
#print axioms JsProof.Test262.LexicalDynamic.call_arguments
#print axioms JsProof.Test262.LexicalDynamic.call_eval
#print axioms JsProof.Test262.LexicalDynamic.directBody
#print axioms JsProof.Test262.LexicalDynamic.direct_normal
#print axioms JsProof.Test262.LexicalDynamic.direct_abrupt
#print axioms JsProof.Test262.LexicalDynamic.Mode
#print axioms JsProof.Test262.LexicalDynamic.allowed
#print axioms JsProof.Test262.LexicalDynamic.Program
#print axioms JsProof.Test262.LexicalDynamic.family
#print axioms JsProof.Test262.LexicalDynamic.Observation
#print axioms JsProof.Test262.LexicalDynamic.install
#print axioms JsProof.Test262.LexicalDynamic.alias
#print axioms JsProof.Test262.LexicalDynamic.make
#print axioms JsProof.Test262.LexicalDynamic.run
#print axioms JsProof.Test262.LexicalDynamic.named
#print axioms JsProof.Test262.LexicalDynamic.globalAfter
#print axioms JsProof.Test262.LexicalDynamic.imported
#print axioms JsProof.Test262.LexicalDynamic.required
#print axioms JsProof.Test262.LexicalDynamic.checkAt
#print axioms JsProof.Test262.LexicalDynamic.check
#print axioms JsProof.Test262.LexicalDynamic.Observed
#print axioms JsProof.Test262.LexicalDynamic.checkAt_iff
#print axioms JsProof.Test262.LexicalDynamic.check_iff
#print axioms JsProof.Test262.LexicalDynamic.indirect_post
#print axioms JsProof.Test262.LexicalDynamic.alias_preserved
#print axioms JsProof.Test262.LexicalDynamic.created_post
#print axioms JsProof.Test262.LexicalDynamic.called_post
#print axioms JsProof.Test262.LexicalDynamic.catches
#print axioms JsProof.Test262.LexicalDynamic.complete
#print axioms JsProof.Test262.LexicalDynamic.executed
#print axioms JsProof.Test262.LexicalDynamic.exactDirective
#print axioms JsProof.Test262.LexicalDynamic.directive_iff
#print axioms JsProof.Test262.LexicalDynamic.statement
#print axioms JsProof.Test262.LexicalDynamic.skipDirective
#print axioms JsProof.Test262.LexicalDynamic.payload
#print axioms JsProof.Test262.LexicalDynamic.inner
#print axioms JsProof.Test262.LexicalDynamic.Parsed
#print axioms JsProof.Test262.LexicalDynamic.parsed
#print axioms JsProof.Test262.LexicalDynamic.directive
#print axioms JsProof.Test262.LexicalDynamic.exact_error
#print axioms JsProof.Test262.LexicalDynamic.dynamic
#print axioms JsProof.Test262.LexicalDynamic.dynamic_iff
#print axioms JsProof.Test262.LexicalDynamic.invoked
#print axioms JsProof.Test262.LexicalDynamic.caught
#print axioms JsProof.Test262.LexicalDynamic.functionBody
#print axioms JsProof.Test262.LexicalDynamic.direct
#print axioms JsProof.Test262.LexicalDynamic.parse
#print axioms JsProof.Test262.LexicalDynamic.read
#print axioms JsProof.Test262.LexicalDynamic.read_iff
#print axioms JsProof.Test262.LexicalDynamic.Pass
#print axioms JsProof.Test262.LexicalDynamic.pass
#print axioms JsProof.Test262.LexicalDynamic.pass_both
#print axioms JsProof.Test262.LexicalDynamic.replay
#print axioms JsProof.Test262.LexicalDynamic.no_strict_direct
#print axioms JsProof.Test262.LexicalDynamic.no_strict_names
#print axioms JsProof.Test262.LexicalDynamic.no_sloppy_call
#print axioms JsProof.Test262.LexicalDynamic.Tests.invoke_sloppy_body
#print axioms JsProof.Test262.LexicalDynamic.Tests.strict_nested
#print axioms JsProof.Test262.LexicalDynamic.Tests.eval_alias
#print axioms JsProof.Test262.LexicalDynamic.Tests.outer_mode
#print axioms JsProof.Test262.LexicalDynamic.Tests.untouched
#print axioms JsProof.Test262.LexicalDynamic.Tests.direct_local
#print axioms JsProof.Test262.LexicalDynamic.Tests.declaration
#print axioms JsProof.Test262.LexicalDynamic.Tests.invalid_strict_binding
#print axioms JsProof.Test262.LexicalDynamic.Tests.missing_directive
#print axioms JsProof.Test262.LexicalDynamic.Tests.escaped_directive
#print axioms JsProof.Test262.LexicalDynamic.Tests.unsupported_syntax
#print axioms JsProof.Test262.LexicalDynamic.Tests.non_intrinsic
#print axioms JsProof.Test262.LexicalDynamic.Tests.extra_statement
#print axioms JsProof.Test262.LexicalDynamic.Tests.wrong_receiver
#print axioms JsProof.Test262.LexicalDynamic.Tests.no_empty_assertion
#print axioms JsProof.Test262.LexicalDynamic.Tests.missing_invocation
#print axioms JsProof.Test262.LexicalDynamic.Tests.strict_inner
#print axioms JsProof.Test262.LexicalDynamic.Tests.body_skipped
#print axioms JsProof.Test262.LexicalDynamic.Tests.value_after_call
