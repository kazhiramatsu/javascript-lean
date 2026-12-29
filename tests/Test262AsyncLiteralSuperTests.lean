import Test262AsyncLiteralSuper
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AsyncLiteralSuper.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p

def parent := "var sup={method(){return 'pass';}};"
def endChain := "Object.setPrototypeOf(child,sup);child.method().then($DONE,$DONE);"

theorem param : test (parent ++ "var child={async method(x=super.method()){var y=await x;" ++
    "assert.sameValue(y,'pass');}};" ++ endChain) = true := by kernel_rfl

theorem fails : test (parent ++ "var child={async method(){var x=await super.method();" ++
    "assert.sameValue(x,'fail');}};" ++ endChain) = false := by kernel_rfl

theorem budget : (driver [1] [1]).run 1 = none := by kernel_rfl
theorem pair : check ⟨false,[55296],[55296]⟩ = true := by kernel_rfl
theorem distinct : check ⟨true,[55296],[65533]⟩ = false := by kernel_rfl
theorem noRejectionObserver : test (parent ++ "var child={async method(){var x=await super.method();" ++
    "assert.sameValue(x,'pass');}};Object.setPrototypeOf(child,sup);child.method().then($DONE);") =
    false := by kernel_rfl
theorem noLineBoundary : test (parent ++ "var child={async method(){var x=await super.method();" ++
    "assert.sameValue(x,'pass');}}" ++ endChain) = false := by kernel_rfl

end JsProof.Test262.AsyncLiteralSuper.Tests

#print axioms JsProof.Test262.AsyncLiteralSuper.Tokens
#print axioms JsProof.Test262.AsyncLiteralSuper.lex
#print axioms JsProof.Test262.AsyncLiteralSuper.Program
#print axioms JsProof.Test262.AsyncLiteralSuper.Read.terminator
#print axioms JsProof.Test262.AsyncLiteralSuper.Read.superMethod
#print axioms JsProof.Test262.AsyncLiteralSuper.Read.body
#print axioms JsProof.Test262.AsyncLiteralSuper.Read.chain
#print axioms JsProof.Test262.AsyncLiteralSuper.parse
#print axioms JsProof.Test262.AsyncLiteralSuper.pair
#print axioms JsProof.Test262.AsyncLiteralSuper.begin
#print axioms JsProof.Test262.AsyncLiteralSuper.prefixRun
#print axioms JsProof.Test262.AsyncLiteralSuper.trace
#print axioms JsProof.Test262.AsyncLiteralSuper.Entered
#print axioms JsProof.Test262.AsyncLiteralSuper.invoked
#print axioms JsProof.Test262.AsyncLiteralSuper.precise
#print axioms JsProof.Test262.AsyncLiteralSuper.actual_frame
#print axioms JsProof.Test262.AsyncLiteralSuper.Task
#print axioms JsProof.Test262.AsyncLiteralSuper.State
#print axioms JsProof.Test262.AsyncLiteralSuper.argument
#print axioms JsProof.Test262.AsyncLiteralSuper.normal
#print axioms JsProof.Test262.AsyncLiteralSuper.outcome
#print axioms JsProof.Test262.AsyncLiteralSuper.accepts
#print axioms JsProof.Test262.AsyncLiteralSuper.start
#print axioms JsProof.Test262.AsyncLiteralSuper.next
#print axioms JsProof.Test262.AsyncLiteralSuper.final
#print axioms JsProof.Test262.AsyncLiteralSuper.driver
#print axioms JsProof.Test262.AsyncLiteralSuper.history
#print axioms JsProof.Test262.AsyncLiteralSuper.Queue
#print axioms JsProof.Test262.AsyncLiteralSuper.Complete
#print axioms JsProof.Test262.AsyncLiteralSuper.opening
#print axioms JsProof.Test262.AsyncLiteralSuper.posted
#print axioms JsProof.Test262.AsyncLiteralSuper.closing
#print axioms JsProof.Test262.AsyncLiteralSuper.complete
#print axioms JsProof.Test262.AsyncLiteralSuper.total
#print axioms JsProof.Test262.AsyncLiteralSuper.valid
#print axioms JsProof.Test262.AsyncLiteralSuper.failed
#print axioms JsProof.Test262.AsyncLiteralSuper.succeeds
#print axioms JsProof.Test262.AsyncLiteralSuper.Effect
#print axioms JsProof.Test262.AsyncLiteralSuper.succeeds_iff
#print axioms JsProof.Test262.AsyncLiteralSuper.check
#print axioms JsProof.Test262.AsyncLiteralSuper.Effects
#print axioms JsProof.Test262.AsyncLiteralSuper.check_iff
#print axioms JsProof.Test262.AsyncLiteralSuper.exact_text
#print axioms JsProof.Test262.AsyncLiteralSuper.Pass
#print axioms JsProof.Test262.AsyncLiteralSuper.pass_both
#print axioms JsProof.Test262.AsyncLiteralSuper.replay
#print axioms JsProof.Test262.AsyncLiteralSuper.Pass.behavior
#print axioms JsProof.Test262.AsyncLiteralSuper.Tests.param
#print axioms JsProof.Test262.AsyncLiteralSuper.Tests.fails
#print axioms JsProof.Test262.AsyncLiteralSuper.Tests.budget
#print axioms JsProof.Test262.AsyncLiteralSuper.Tests.pair
#print axioms JsProof.Test262.AsyncLiteralSuper.Tests.distinct
#print axioms JsProof.Test262.AsyncLiteralSuper.Tests.noRejectionObserver
#print axioms JsProof.Test262.AsyncLiteralSuper.Tests.noLineBoundary
