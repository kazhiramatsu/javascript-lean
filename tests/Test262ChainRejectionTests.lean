import Test262ChainRejection
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 36000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.ChainRejection.Tests

def marked (src : String) : Bool :=
  match lex src with
  | .ok ts => (parse ts).any check
  | .error _ => false

def sample (method field result : String) :=
  "const a=undefined;const c={d:Promise.resolve(2)};" ++
  "async function checkAssertions(){assert.sameValue(await a?.b,undefined);" ++
  "assert.sameValue(await c?.d,2);Promise.prototype.x=4;" ++
  "var res=await Promise.resolve(undefined)?.x;assert.sameValue(res,4);" ++
  "Promise.prototype.y=9;var res=await Promise." ++ method ++ "(undefined)?." ++ field ++
  ";assert.sameValue(res," ++ result ++ ");c.e=Promise.resolve(7);" ++
  "assert.sameValue(await c?.e,7);}asyncTest(checkAssertions);"

theorem separate : marked (sample "reject" "y" "9") = true := by kernel_rfl
theorem other_member : marked (sample "reject" "x" "4") = true := by kernel_rfl
theorem expectation : marked (sample "reject" "x" "9") = false := by kernel_rfl
theorem successful : marked (sample "resolve" "y" "9") = false := by kernel_rfl
theorem tail : marked (sample "reject" "y" "9" ++ "c.e.then($DONE);") = false := by kernel_rfl
theorem outside : marked (sample "reject" "then" "9") = false := by kernel_rfl

end JsProof.Test262.ChainRejection.Tests

#print axioms JsProof.Test262.ChainRejection.Program
#print axioms JsProof.Test262.ChainRejection.datum
#print axioms JsProof.Test262.ChainRejection.initial
#print axioms JsProof.Test262.ChainRejection.optional
#print axioms JsProof.Test262.ChainRejection.cut
#print axioms JsProof.Test262.ChainRejection.read
#print axioms JsProof.Test262.ChainRejection.fresh
#print axioms JsProof.Test262.ChainRejection.basePromise
#print axioms JsProof.Test262.ChainRejection.subscribed
#print axioms JsProof.Test262.ChainRejection.putAndRead
#print axioms JsProof.Test262.ChainRejection.property
#print axioms JsProof.Test262.ChainRejection.Tag
#print axioms JsProof.Test262.ChainRejection.Data
#print axioms JsProof.Test262.ChainRejection.State
#print axioms JsProof.Test262.ChainRejection.Task
#print axioms JsProof.Test262.ChainRejection.fulfilled
#print axioms JsProof.Test262.ChainRejection.launch
#print axioms JsProof.Test262.ChainRejection.member
#print axioms JsProof.Test262.ChainRejection.rejection_is_separate
#print axioms JsProof.Test262.ChainRejection.advance
#print axioms JsProof.Test262.ChainRejection.expected
#print axioms JsProof.Test262.ChainRejection.reactBody
#print axioms JsProof.Test262.ChainRejection.react
#print axioms JsProof.Test262.ChainRejection.passBody
#print axioms JsProof.Test262.ChainRejection.driver
#print axioms JsProof.Test262.ChainRejection.rejected
#print axioms JsProof.Test262.ChainRejection.check
#print axioms JsProof.Test262.ChainRejection.history
#print axioms JsProof.Test262.ChainRejection.from_start
#print axioms JsProof.Test262.ChainRejection.reason
#print axioms JsProof.Test262.ChainRejection.Finding
#print axioms JsProof.Test262.ChainRejection.sound
#print axioms JsProof.Test262.ChainRejection.lex
#print axioms JsProof.Test262.ChainRejection.Read.nat
#print axioms JsProof.Test262.ChainRejection.Read.finish
#print axioms JsProof.Test262.ChainRejection.Read.argument
#print axioms JsProof.Test262.ChainRejection.Read.selected
#print axioms JsProof.Test262.ChainRejection.Read.access
#print axioms JsProof.Test262.ChainRejection.Read.script
#print axioms JsProof.Test262.ChainRejection.parse
#print axioms JsProof.Test262.ChainRejection.parse_iff
#print axioms JsProof.Test262.ChainRejection.Diagnostic
#print axioms JsProof.Test262.ChainRejection.diagnostic
#print axioms JsProof.Test262.ChainRejection.no_clean_execution
#print axioms JsProof.Test262.ChainRejection.Tests.marked
#print axioms JsProof.Test262.ChainRejection.Tests.sample
#print axioms JsProof.Test262.ChainRejection.Tests.separate
#print axioms JsProof.Test262.ChainRejection.Tests.other_member
#print axioms JsProof.Test262.ChainRejection.Tests.expectation
#print axioms JsProof.Test262.ChainRejection.Tests.successful
#print axioms JsProof.Test262.ChainRejection.Tests.tail
#print axioms JsProof.Test262.ChainRejection.Tests.outside
#print axioms JsProof.Test262.ChainRejection.Effects
#print axioms JsProof.Test262.ChainRejection.Begin
#print axioms JsProof.Test262.ChainRejection.begin_iff
#print axioms JsProof.Test262.ChainRejection.Continue
#print axioms JsProof.Test262.ChainRejection.continue_iff
#print axioms JsProof.Test262.ChainRejection.Resume
#print axioms JsProof.Test262.ChainRejection.compare
#print axioms JsProof.Test262.ChainRejection.reject
#print axioms JsProof.Test262.ChainRejection.resume_iff
#print axioms JsProof.Test262.ChainRejection.Specification
#print axioms JsProof.Test262.ChainRejection.implements
#print axioms JsProof.Test262.ChainRejection.Witness
#print axioms JsProof.Test262.ChainRejection.interpret
#print axioms JsProof.Test262.ChainRejection.Witness.excludes_conformance
