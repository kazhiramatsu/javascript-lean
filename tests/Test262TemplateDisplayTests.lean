import Test262TemplateDisplay
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.TemplateDisplay.Tests


open GeneratorMeta (ascii)
def accepts (s : String) : Bool :=
  match lex s with
  | .ok ts => match parse ts with
    | some p => check p
    | none => false
  | .error _ => false



def arithmetic (name : String) :=
  "var " ++ name ++ "=`${1}2`/3;assert.sameValue(" ++ name ++ ",4,'prefix');"

def scenario (inside : String) :=
  arithmetic "a" ++ arithmetic "b" ++ arithmetic "c" ++ arithmetic "d" ++
    "var e=`" ++ inside ++ "`;assert.sameValue(e,'ab','display');"

theorem repeated_number : accepts (scenario "${/a/.source}${/b/.source}") = true := by kernel_rfl

theorem significant_spaces : accepts (scenario "${/ a /.source}${/b/.source}") =
    false := by kernel_rfl

theorem different_second : accepts (scenario "${/a/.source}${/a/.source}") =
    false := by kernel_rfl


end JsProof.Test262.TemplateDisplay.Tests

#print axioms JsProof.Test262.TemplateDisplay.left
#print axioms JsProof.Test262.TemplateDisplay.right
#print axioms JsProof.Test262.TemplateDisplay.text
#print axioms JsProof.Test262.TemplateDisplay.Admitted
#print axioms JsProof.Test262.TemplateDisplay.alternate
#print axioms JsProof.Test262.TemplateDisplay.leftOther
#print axioms JsProof.Test262.TemplateDisplay.rightOther
#print axioms JsProof.Test262.TemplateDisplay.plain_left
#print axioms JsProof.Test262.TemplateDisplay.plain_right
#print axioms JsProof.Test262.TemplateDisplay.escaped_left
#print axioms JsProof.Test262.TemplateDisplay.escaped_right
#print axioms JsProof.Test262.TemplateDisplay.plain_valid
#print axioms JsProof.Test262.TemplateDisplay.escaped_first
#print axioms JsProof.Test262.TemplateDisplay.escaped_second
#print axioms JsProof.Test262.TemplateDisplay.other_inputs
#print axioms JsProof.Test262.TemplateDisplay.observe
#print axioms JsProof.Test262.TemplateDisplay.observation
#print axioms JsProof.Test262.TemplateDisplay.getters
#print axioms JsProof.Test262.TemplateDisplay.Program
#print axioms JsProof.Test262.TemplateDisplay.Program.tests
#print axioms JsProof.Test262.TemplateDisplay.globals
#print axioms JsProof.Test262.TemplateDisplay.prepare
#print axioms JsProof.Test262.TemplateDisplay.Prepared
#print axioms JsProof.Test262.TemplateDisplay.prepared_iff
#print axioms JsProof.Test262.TemplateDisplay.Result
#print axioms JsProof.Test262.TemplateDisplay.actual
#print axioms JsProof.Test262.TemplateDisplay.expected
#print axioms JsProof.Test262.TemplateDisplay.committed
#print axioms JsProof.Test262.TemplateDisplay.assignment
#print axioms JsProof.Test262.TemplateDisplay.execute
#print axioms JsProof.Test262.TemplateDisplay.report
#print axioms JsProof.Test262.TemplateDisplay.follows
#print axioms JsProof.Test262.TemplateDisplay.criterion
#print axioms JsProof.Test262.TemplateDisplay.Universal
#print axioms JsProof.Test262.TemplateDisplay.not_universal
#print axioms JsProof.Test262.TemplateDisplay.check
#print axioms JsProof.Test262.TemplateDisplay.Findings
#print axioms JsProof.Test262.TemplateDisplay.findings
#print axioms JsProof.Test262.TemplateDisplay.check_iff
#print axioms JsProof.Test262.TemplateDisplay.lex
#print axioms JsProof.Test262.TemplateDisplay.Read.rawText
#print axioms JsProof.Test262.TemplateDisplay.Read.expression
#print axioms JsProof.Test262.TemplateDisplay.Read.grouped
#print axioms JsProof.Test262.TemplateDisplay.Read.test
#print axioms JsProof.Test262.TemplateDisplay.Read.pair
#print axioms JsProof.Test262.TemplateDisplay.Read.split_pair
#print axioms JsProof.Test262.TemplateDisplay.Read.script
#print axioms JsProof.Test262.TemplateDisplay.parse
#print axioms JsProof.Test262.TemplateDisplay.parse_iff
#print axioms JsProof.Test262.TemplateDisplay.Diagnostic
#print axioms JsProof.Test262.TemplateDisplay.diagnostic_both
#print axioms JsProof.Test262.TemplateDisplay.replay
#print axioms JsProof.Test262.TemplateDisplay.Diagnostic.counterexample
#print axioms JsProof.Test262.TemplateDisplay.Tests.repeated_number
#print axioms JsProof.Test262.TemplateDisplay.Tests.significant_spaces
#print axioms JsProof.Test262.TemplateDisplay.Tests.different_second
