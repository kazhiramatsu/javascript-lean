import Test262EqualityEval
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.EqualityEval.Tests

def test (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => check p


def guardCode (condition : String) := "if(" ++ condition ++ "){throw new Test262Error('bad');}"
def once := guardCode "eval('var x')!==undefined"

theorem present : test once = true := by kernel_rfl
theorem before : test (guardCode "(void 0!=null)!==false" ++ once) = true := by kernel_rfl
theorem after : test (once ++ guardCode "!(undefined!==null)") = true := by kernel_rfl
theorem encoded : test (guardCode "!(void 0===eval('\\u0076ar x'))") = true := by kernel_rfl
theorem loose : test (guardCode "(eval('var x')==null)!==true") = true := by kernel_rfl
theorem wrong : test (guardCode "!(null===eval('var x'))") = false := by kernel_rfl
theorem twice : test (once ++ once) = false := by kernel_rfl
theorem missing : test (guardCode "undefined===null") = false := by kernel_rfl
theorem renamed : test (guardCode "eval('var z')!==undefined") = false := by kernel_rfl
theorem assigned : test (guardCode "eval('var x=0')!==undefined") = false := by kernel_rfl
theorem indirect : test (guardCode "(0,eval)('var x')!==undefined") = false := by kernel_rfl
theorem extra : test (guardCode "eval('var x',0)!==undefined") = false := by kernel_rfl
theorem shadow : test ("var undefined; " ++ once) = false := by kernel_rfl
theorem unfinished : test ("if(eval('var x')!==undefined){throw\nnew Test262Error('bad');}") = false := by kernel_rfl
theorem hidden : test (once ++ "eval('more()');") = false := by kernel_rfl


end JsProof.Test262.EqualityEval.Tests

#print axioms JsProof.Test262.EqualityEval.source
#print axioms JsProof.Test262.EqualityEval.declaration
#print axioms JsProof.Test262.EqualityEval.initial
#print axioms JsProof.Test262.EqualityEval.finalState
#print axioms JsProof.Test262.EqualityEval.state
#print axioms JsProof.Test262.EqualityEval.pristine
#print axioms JsProof.Test262.EqualityEval.parsed
#print axioms JsProof.Test262.EqualityEval.Performed
#print axioms JsProof.Test262.EqualityEval.eval_call
#print axioms JsProof.Test262.EqualityEval.no_permission
#print axioms JsProof.Test262.EqualityEval.strict_effect
#print axioms JsProof.Test262.EqualityEval.sloppy_effect
#print axioms JsProof.Test262.EqualityEval.Term
#print axioms JsProof.Test262.EqualityEval.eval
#print axioms JsProof.Test262.EqualityEval.Evaluated
#print axioms JsProof.Test262.EqualityEval.eval_iff
#print axioms JsProof.Test262.EqualityEval.Nullish
#print axioms JsProof.Test262.EqualityEval.Term.count
#print axioms JsProof.Test262.EqualityEval.Evaluated.nullish
#print axioms JsProof.Test262.EqualityEval.answer
#print axioms JsProof.Test262.EqualityEval.Compared
#print axioms JsProof.Test262.EqualityEval.justified
#print axioms JsProof.Test262.EqualityEval.Compared.unique
#print axioms JsProof.Test262.EqualityEval.Condition
#print axioms JsProof.Test262.EqualityEval.step
#print axioms JsProof.Test262.EqualityEval.Step
#print axioms JsProof.Test262.EqualityEval.step_iff
#print axioms JsProof.Test262.EqualityEval.Program
#print axioms JsProof.Test262.EqualityEval.count
#print axioms JsProof.Test262.EqualityEval.drive
#print axioms JsProof.Test262.EqualityEval.Steps
#print axioms JsProof.Test262.EqualityEval.drive_iff
#print axioms JsProof.Test262.EqualityEval.Steps.counted
#print axioms JsProof.Test262.EqualityEval.run
#print axioms JsProof.Test262.EqualityEval.Runs
#print axioms JsProof.Test262.EqualityEval.run_iff
#print axioms JsProof.Test262.EqualityEval.Runs.once
#print axioms JsProof.Test262.EqualityEval.Runs.global
#print axioms JsProof.Test262.EqualityEval.Runs.hidden
#print axioms JsProof.Test262.EqualityEval.Tokens
#print axioms JsProof.Test262.EqualityEval.lex
#print axioms JsProof.Test262.EqualityEval.Read.term
#print axioms JsProof.Test262.EqualityEval.Read.exact_text
#print axioms JsProof.Test262.EqualityEval.Read.condition
#print axioms JsProof.Test262.EqualityEval.Read.program
#print axioms JsProof.Test262.EqualityEval.parse
#print axioms JsProof.Test262.EqualityEval.succeeds
#print axioms JsProof.Test262.EqualityEval.check
#print axioms JsProof.Test262.EqualityEval.Effects
#print axioms JsProof.Test262.EqualityEval.succeeds_iff
#print axioms JsProof.Test262.EqualityEval.check_iff
#print axioms JsProof.Test262.EqualityEval.Pass
#print axioms JsProof.Test262.EqualityEval.pass_both
#print axioms JsProof.Test262.EqualityEval.replay
#print axioms JsProof.Test262.EqualityEval.Pass.post
#print axioms JsProof.Test262.EqualityEval.Tests.present
#print axioms JsProof.Test262.EqualityEval.Tests.before
#print axioms JsProof.Test262.EqualityEval.Tests.after
#print axioms JsProof.Test262.EqualityEval.Tests.encoded
#print axioms JsProof.Test262.EqualityEval.Tests.loose
#print axioms JsProof.Test262.EqualityEval.Tests.wrong
#print axioms JsProof.Test262.EqualityEval.Tests.twice
#print axioms JsProof.Test262.EqualityEval.Tests.missing
#print axioms JsProof.Test262.EqualityEval.Tests.renamed
#print axioms JsProof.Test262.EqualityEval.Tests.assigned
#print axioms JsProof.Test262.EqualityEval.Tests.indirect
#print axioms JsProof.Test262.EqualityEval.Tests.extra
#print axioms JsProof.Test262.EqualityEval.Tests.shadow
#print axioms JsProof.Test262.EqualityEval.Tests.unfinished
#print axioms JsProof.Test262.EqualityEval.Tests.hidden
