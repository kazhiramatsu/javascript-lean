import Test262JumpEval
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.JumpEval.Tests

def accepted (src : String) : Bool :=
  match lex src with
  | .ok ts => match parse ts with
    | some task => check task
    | none => false
  | .error _ => false


def source (inner : String) := "var x=0,y=0;try{LABEL1:do{x++;eval('" ++ inner ++
  "');y++;}while(0);throw new Test262Error('ok');}catch(e){if(!(e instanceof SyntaxError)){throw new Test262Error('wrong');}}"

example : accepted (source "break /* here */ LABEL1;") = true := by kernel_rfl
example : accepted (source "continue NONEXISTENT") = false := by kernel_rfl
example : accepted (source "continue LABEL1") = true := by kernel_rfl
example : accepted (source "break LABEL1") = true := by kernel_rfl
example : accepted (source "break\\nLABEL1") = false := by kernel_rfl
example : accepted (source "break LABEL1; x++;") = false := by kernel_rfl
example : accepted (source "break LABEL1MORE") = false := by kernel_rfl
example : accepted (source "break") = false := by kernel_rfl
example : accepted (source "continue /*") = false := by kernel_rfl
example : accepted (source "LABEL1:do{break LABEL1;}while(0);") = false := by kernel_rfl
example : accepted (source "true") = false := by kernel_rfl
example : accepted (source "throw new SyntaxError()") = false := by kernel_rfl
example : accepted (source "continue LABEL1" ++ ";") = false := by kernel_rfl
example : invalid ⟨false,"L"⟩ ⟨["L"],[]⟩ = false := by kernel_rfl
example : invalid ⟨true,"L"⟩ ⟨["L"],[]⟩ = true := by kernel_rfl
example : invalid ⟨true,"L"⟩ (enterEval ⟨["L"],["L"]⟩) = true := by kernel_rfl
example : perform enclosing (GeneratorMeta.ascii "bad!") {} = none := by kernel_rfl

end JsProof.Test262.JumpEval.Tests

#print axioms JsProof.Test262.JumpEval.Context
#print axioms JsProof.Test262.JumpEval.Jump
#print axioms JsProof.Test262.JumpEval.active
#print axioms JsProof.Test262.JumpEval.invalid
#print axioms JsProof.Test262.JumpEval.absent_iff
#print axioms JsProof.Test262.JumpEval.enterEval
#print axioms JsProof.Test262.JumpEval.isolated
#print axioms JsProof.Test262.JumpEval.enclosing
#print axioms JsProof.Test262.JumpEval.only_inside
#print axioms JsProof.Test262.JumpEval.keyword
#print axioms JsProof.Test262.JumpEval.endStatement
#print axioms JsProof.Test262.JumpEval.statement
#print axioms JsProof.Test262.JumpEval.decode
#print axioms JsProof.Test262.JumpEval.Parsed
#print axioms JsProof.Test262.JumpEval.decoded
#print axioms JsProof.Test262.JumpEval.exact_target
#print axioms JsProof.Test262.JumpEval.realm
#print axioms JsProof.Test262.JumpEval.instanceObject
#print axioms JsProof.Test262.JumpEval.allocateError
#print axioms JsProof.Test262.JumpEval.fresh
#print axioms JsProof.Test262.JumpEval.syntaxInstance
#print axioms JsProof.Test262.JumpEval.State
#print axioms JsProof.Test262.JumpEval.entering
#print axioms JsProof.Test262.JumpEval.perform
#print axioms JsProof.Test262.JumpEval.abort
#print axioms JsProof.Test262.JumpEval.only_parsed
#print axioms JsProof.Test262.JumpEval.Action
#print axioms JsProof.Test262.JumpEval.advance
#print axioms JsProof.Test262.JumpEval.failure
#print axioms JsProof.Test262.JumpEval.sequence
#print axioms JsProof.Test262.JumpEval.body
#print axioms JsProof.Test262.JumpEval.loop
#print axioms JsProof.Test262.JumpEval.block
#print axioms JsProof.Test262.JumpEval.instanceTest
#print axioms JsProof.Test262.JumpEval.handler
#print axioms JsProof.Test262.JumpEval.evaluate
#print axioms JsProof.Test262.JumpEval.afterX
#print axioms JsProof.Test262.JumpEval.exception
#print axioms JsProof.Test262.JumpEval.post
#print axioms JsProof.Test262.JumpEval.raised
#print axioms JsProof.Test262.JumpEval.through_loop
#print axioms JsProof.Test262.JumpEval.skips_sentinel
#print axioms JsProof.Test262.JumpEval.execution
#print axioms JsProof.Test262.JumpEval.Program
#print axioms JsProof.Test262.JumpEval.clean
#print axioms JsProof.Test262.JumpEval.check
#print axioms JsProof.Test262.JumpEval.Observed
#print axioms JsProof.Test262.JumpEval.complete
#print axioms JsProof.Test262.JumpEval.check_iff
#print axioms JsProof.Test262.JumpEval.execution_unique
#print axioms JsProof.Test262.JumpEval.lex
#print axioms JsProof.Test262.JumpEval.parse
#print axioms JsProof.Test262.JumpEval.Pass
#print axioms JsProof.Test262.JumpEval.pass_both
#print axioms JsProof.Test262.JumpEval.replay
