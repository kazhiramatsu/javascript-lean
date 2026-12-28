import Test262LexicalInit
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.LexicalInit.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def expect (expression : String) :=
  "assert.throws(ReferenceError,function(){" ++ expression ++ "});"

def via (body tail : String) :=
  "function f(){" ++ body ++ "}" ++ expect "f();" ++ tail

theorem before_const_write :
    accepted (via "x=1;" "const x=1;") = true := by kernel_rfl

theorem wrong_target :
    accepted (expect "{let x=y+1;}") = false := by kernel_rfl

theorem no_binding :
    accepted (expect "{x;}") = false := by kernel_rfl

theorem wrong_scope :
    accepted (expect "x;let x;") = false := by kernel_rfl

theorem declaration_first :
    accepted ("let x;" ++ via "return x+1;" "") = false := by kernel_rfl

theorem wrong_constructor :
    accepted "assert.throws(TypeError,function(){{const x=x+1;}});" = false := by kernel_rfl

theorem wrong_closure :
    accepted (via "return y+1;" "let x;") = false := by kernel_rfl

theorem line_return :
    accepted (via "return\nx+1;" "let x;") = false := by kernel_rfl

theorem extra_callback :
    accepted (expect "{let x=x+1;}f();") = false := by kernel_rfl

theorem missing_close :
    accepted ("{" ++ via "return x+1;" "let x;") = false := by kernel_rfl

theorem extra_code :
    accepted (via "x=1;" "let x;" ++ "f();") = false := by kernel_rfl

theorem attempt_self :
    attempt ⟨.procedure,true,.initializer⟩ false 9 [] [] =
      some (.error (.temporal 9),reserve 9 true []) := by kernel_rfl

theorem silent_mutation :
    throws .reference (some (.ok .undef,[])) = none := by kernel_rfl

theorem no_confusion :
    throws .reference (some (.error (.immutable 7),[])) = none := by kernel_rfl

theorem wrong_early :
    throws .typeError (some (.error (.temporal 7),[])) = none := by kernel_rfl

theorem legacy :
    publish ⟨.block,true,.closure .getter⟩ false true = some true := by kernel_rfl

theorem isolated :
    publish ⟨.block,true,.closure .getter⟩ true true = some false := by kernel_rfl

end JsProof.Test262.LexicalInit.Tests

#print axioms JsProof.Test262.LexicalInit.Site
#print axioms JsProof.Test262.LexicalInit.Chain
#print axioms JsProof.Test262.LexicalInit.Binding
#print axioms JsProof.Test262.LexicalInit.Store
#print axioms JsProof.Test262.LexicalInit.lookup
#print axioms JsProof.Test262.LexicalInit.reserve
#print axioms JsProof.Test262.LexicalInit.initialized
#print axioms JsProof.Test262.LexicalInit.install
#print axioms JsProof.Test262.LexicalInit.own
#print axioms JsProof.Test262.LexicalInit.reserved
#print axioms JsProof.Test262.LexicalInit.other
#print axioms JsProof.Test262.LexicalInit.once
#print axioms JsProof.Test262.LexicalInit.bind
#print axioms JsProof.Test262.LexicalInit.through
#print axioms JsProof.Test262.LexicalInit.empty_contexts
#print axioms JsProof.Test262.LexicalInit.found
#print axioms JsProof.Test262.LexicalInit.shadow
#print axioms JsProof.Test262.LexicalInit.Fault
#print axioms JsProof.Test262.LexicalInit.Access
#print axioms JsProof.Test262.LexicalInit.Exit
#print axioms JsProof.Test262.LexicalInit.Outcome
#print axioms JsProof.Test262.LexicalInit.access
#print axioms JsProof.Test262.LexicalInit.temporal
#print axioms JsProof.Test262.LexicalInit.ready
#print axioms JsProof.Test262.LexicalInit.set_const
#print axioms JsProof.Test262.LexicalInit.set_let
#print axioms JsProof.Test262.LexicalInit.newly_bound
#print axioms JsProof.Test262.LexicalInit.retained
#print axioms JsProof.Test262.LexicalInit.outer_unchanged
#print axioms JsProof.Test262.LexicalInit.Expression
#print axioms JsProof.Test262.LexicalInit.Expression.op
#print axioms JsProof.Test262.LexicalInit.plusOne
#print axioms JsProof.Test262.LexicalInit.applyValue
#print axioms JsProof.Test262.LexicalInit.evaluate
#print axioms JsProof.Test262.LexicalInit.before
#print axioms JsProof.Test262.LexicalInit.after_read
#print axioms JsProof.Test262.LexicalInit.Body
#print axioms JsProof.Test262.LexicalInit.Body.code
#print axioms JsProof.Test262.LexicalInit.Closure
#print axioms JsProof.Test262.LexicalInit.Closure.call
#print axioms JsProof.Test262.LexicalInit.captured
#print axioms JsProof.Test262.LexicalInit.reading
#print axioms JsProof.Test262.LexicalInit.writing
#print axioms JsProof.Test262.LexicalInit.writing_const
#print axioms JsProof.Test262.LexicalInit.one_plus
#print axioms JsProof.Test262.LexicalInit.undefined_plus
#print axioms JsProof.Test262.LexicalInit.initialValue
#print axioms JsProof.Test262.LexicalInit.afterwards
#print axioms JsProof.Test262.LexicalInit.after
#print axioms JsProof.Test262.LexicalInit.SiteKind
#print axioms JsProof.Test262.LexicalInit.Use
#print axioms JsProof.Test262.LexicalInit.Program
#print axioms JsProof.Test262.LexicalInit.Program.captures
#print axioms JsProof.Test262.LexicalInit.Program.allowed
#print axioms JsProof.Test262.LexicalInit.env
#print axioms JsProof.Test262.LexicalInit.declareAfter
#print axioms JsProof.Test262.LexicalInit.finishDirect
#print axioms JsProof.Test262.LexicalInit.attempt
#print axioms JsProof.Test262.LexicalInit.attempted
#print axioms JsProof.Test262.LexicalInit.ErrorKind
#print axioms JsProof.Test262.LexicalInit.Fault.kind
#print axioms JsProof.Test262.LexicalInit.throws
#print axioms JsProof.Test262.LexicalInit.throws_iff
#print axioms JsProof.Test262.LexicalInit.visible
#print axioms JsProof.Test262.LexicalInit.publish
#print axioms JsProof.Test262.LexicalInit.publication
#print axioms JsProof.Test262.LexicalInit.Report
#print axioms JsProof.Test262.LexicalInit.run
#print axioms JsProof.Test262.LexicalInit.target
#print axioms JsProof.Test262.LexicalInit.run_exact
#print axioms JsProof.Test262.LexicalInit.witness
#print axioms JsProof.Test262.LexicalInit.recalled
#print axioms JsProof.Test262.LexicalInit.conclusion
#print axioms JsProof.Test262.LexicalInit.script_result
#print axioms JsProof.Test262.LexicalInit.Scenario
#print axioms JsProof.Test262.LexicalInit.verified
#print axioms JsProof.Test262.LexicalInit.Observed
#print axioms JsProof.Test262.LexicalInit.check
#print axioms JsProof.Test262.LexicalInit.check_iff
#print axioms JsProof.Test262.LexicalInit.lex
#print axioms JsProof.Test262.LexicalInit.scope
#print axioms JsProof.Test262.LexicalInit.close
#print axioms JsProof.Test262.LexicalInit.assertion
#print axioms JsProof.Test262.LexicalInit.endAssertion
#print axioms JsProof.Test262.LexicalInit.keyword
#print axioms JsProof.Test262.LexicalInit.declaration
#print axioms JsProof.Test262.LexicalInit.direct
#print axioms JsProof.Test262.LexicalInit.functionBody
#print axioms JsProof.Test262.LexicalInit.capturedUse
#print axioms JsProof.Test262.LexicalInit.parse
#print axioms JsProof.Test262.LexicalInit.Pass
#print axioms JsProof.Test262.LexicalInit.pass_both
#print axioms JsProof.Test262.LexicalInit.replay
#print axioms JsProof.Test262.LexicalInit.Tests.before_const_write
#print axioms JsProof.Test262.LexicalInit.Tests.wrong_target
#print axioms JsProof.Test262.LexicalInit.Tests.no_binding
#print axioms JsProof.Test262.LexicalInit.Tests.wrong_scope
#print axioms JsProof.Test262.LexicalInit.Tests.declaration_first
#print axioms JsProof.Test262.LexicalInit.Tests.wrong_constructor
#print axioms JsProof.Test262.LexicalInit.Tests.wrong_closure
#print axioms JsProof.Test262.LexicalInit.Tests.line_return
#print axioms JsProof.Test262.LexicalInit.Tests.extra_callback
#print axioms JsProof.Test262.LexicalInit.Tests.missing_close
#print axioms JsProof.Test262.LexicalInit.Tests.extra_code
#print axioms JsProof.Test262.LexicalInit.Tests.attempt_self
#print axioms JsProof.Test262.LexicalInit.Tests.silent_mutation
#print axioms JsProof.Test262.LexicalInit.Tests.no_confusion
#print axioms JsProof.Test262.LexicalInit.Tests.wrong_early
#print axioms JsProof.Test262.LexicalInit.Tests.legacy
#print axioms JsProof.Test262.LexicalInit.Tests.isolated
