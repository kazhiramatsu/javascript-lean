import Test262SmEvalSyntax
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmEvalSyntax.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "assert.throws(SyntaxError,function(){eval(\"await 37\");});" = some true := by kernel_rfl
example : inspect "var BUGNUMBER=10; var summary=\"more errors\";assert.throws(SyntaxError,()=>eval(\"yield   0\"),\"x\");" = some true := by kernel_rfl
example : inspect "assert.throws(SyntaxError,()=>eval(\"for await(let x of []){}\"),'z');assert.throws(SyntaxError,()=>eval(\"async function f(){for await await(let x of []){} }\"),\"q\");" = some true := by kernel_rfl
example : inspect "assert.throws(SyntaxError,function(){eval(\"await\\n37\");});" = some false := by kernel_rfl
example : inspect "assert.throws(SyntaxError,function(){eval(\"await/*\\n*/37\");});" = some false := by kernel_rfl
example : inspect "var BUGNUMBER=10; var summary=\"more errors\";assert.throws(SyntaxError,()=>eval(\"yield\\n0\"),\"x\");" = some false := by kernel_rfl
example : inspect "assert.throws(TypeError,function(){eval(\"await 37\");});" = none := by kernel_rfl
example : inspect "var BUGNUMBER=10; var summary=\"more errors\";assert.throws(SyntaxError,()\n=>eval(\"yield   0\"),\"x\");" = none := by kernel_rfl
example : inspect "assert.throws(SyntaxError,()=>eval(\"for await(let x of []){}\"),'z');assert.throws(SyntaxError,()=>eval(\"async function f(){for await(let x of []){} }\"),\"q\");" = some false := by kernel_rfl
example : inspect "assert.throws(SyntaxError,function(){eval(\"other 37\");});" = some false := by kernel_rfl
example : inspect "var BUGNUMBER=10; var summary=\"more errors\";assert.throws(SyntaxError,()=>eval(\"yield   0\"),\"x\");assert.throws(SyntaxError,function(){eval(\"await 37\");});assert.throws(SyntaxError,()=>eval(\"for await(let x of []){}\"),'z');assert.throws(SyntaxError,()=>eval(\"async function f(){for await await(let x of []){} }\"),\"q\");" = some true := by kernel_rfl
example : inspect "var BUGNUMBER=10; var summary=\"more errors\";assert.throws(SyntaxError,()=>eval(\"yield   0\"),\"x\");0;" = none := by kernel_rfl
example : inspect "" = none := by kernel_rfl

end JsProof.Test262.SmEvalSyntax.Tests

#print axioms JsProof.Test262.SmCaught.syntaxObject
#print axioms JsProof.Test262.SmCaught.Ready
#print axioms JsProof.Test262.SmCaught.initial
#print axioms JsProof.Test262.SmCaught.next
#print axioms JsProof.Test262.SmCaught.raise
#print axioms JsProof.Test262.SmCaught.catchError
#print axioms JsProof.Test262.SmCaught.Ready.after
#print axioms JsProof.Test262.SmCaught.Ready.lookup
#print axioms JsProof.Test262.SmCaught.Checked
#print axioms JsProof.Test262.SmCaught.Ready.caught
#print axioms JsProof.Test262.SmCaught.Ready.different
#print axioms JsProof.Test262.SmCaught.Checks
#print axioms JsProof.Test262.SmCaught.Ready.many
#print axioms JsProof.Test262.SmCaught.Checks.state
#print axioms JsProof.Test262.SmCaught.Probe
#print axioms JsProof.Test262.SmCaught.engine
#print axioms JsProof.Test262.SmCaught.Rejected
#print axioms JsProof.Test262.SmCaught.rejected_iff
#print axioms JsProof.Test262.SmCaught.closed
#print axioms JsProof.Test262.SmEvalSyntax.lex
#print axioms JsProof.Test262.SmEvalSyntax.Fault
#print axioms JsProof.Test262.SmEvalSyntax.classify
#print axioms JsProof.Test262.SmEvalSyntax.diagnose
#print axioms JsProof.Test262.SmEvalSyntax.invalid
#print axioms JsProof.Test262.SmEvalSyntax.Recovered
#print axioms JsProof.Test262.SmEvalSyntax.recovered_iff
#print axioms JsProof.Test262.SmEvalSyntax.no_asi
#print axioms JsProof.Test262.SmEvalSyntax.Test
#print axioms JsProof.Test262.SmEvalSyntax.Program
#print axioms JsProof.Test262.SmEvalSyntax.Decode.heading
#print axioms JsProof.Test262.SmEvalSyntax.Decode.assertion
#print axioms JsProof.Test262.SmEvalSyntax.Decode.rest
#print axioms JsProof.Test262.SmEvalSyntax.parse
#print axioms JsProof.Test262.SmEvalSyntax.globals
#print axioms JsProof.Test262.SmEvalSyntax.start
#print axioms JsProof.Test262.SmEvalSyntax.present
#print axioms JsProof.Test262.SmEvalSyntax.summary
#print axioms JsProof.Test262.SmEvalSyntax.Attempts
#print axioms JsProof.Test262.SmEvalSyntax.Attempts.steps
#print axioms JsProof.Test262.SmEvalSyntax.allBad
#print axioms JsProof.Test262.SmEvalSyntax.allBad_iff
#print axioms JsProof.Test262.SmEvalSyntax.approved
#print axioms JsProof.Test262.SmEvalSyntax.Runs
#print axioms JsProof.Test262.SmEvalSyntax.approved_iff
#print axioms JsProof.Test262.SmEvalSyntax.Pass
#print axioms JsProof.Test262.SmEvalSyntax.verified
#print axioms JsProof.Test262.SmEvalSyntax.Pass.replay
