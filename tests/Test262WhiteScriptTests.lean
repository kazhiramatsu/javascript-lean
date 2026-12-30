import Test262WhiteScript
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.WhiteScript.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)

example : inspect false " var\u000bx\u000c=\t7;assert.sameValue(x,7);" = some true := by kernel_rfl
example : inspect false "var x=5; //\u000c  x=2;\nif(x!==5){throw new Test262Error(\"bad\"+(x));}" = some true := by kernel_rfl
example : inspect false "if(\"\u000b- \" !== \"\\u000B-\\u00a0\"){throw new Test262Error(\"space\");}" = some true := by kernel_rfl
example : inspect true "eval(\"/*\\u00a0*/\");var x=99;eval(\"//\\u000Bx=0;\");if(x!==99){throw new Test262Error(\"comment\"+(x));}" = some true := by kernel_rfl
example : inspect true "if(eval(\"'\\u00a0ok'\")!==\"\\u00a0ok\"){throw new Test262Error(\"text\");}" = some true := by kernel_rfl
example : inspect true "assert.throws(SyntaxError,function(){eval(\"var\\u180Ex;\");});" = some true := by kernel_rfl
example : inspect false " var\u000bx\u000c=\t7;assert.sameValue(x,6);" = some false := by kernel_rfl
example : inspect false "var x=5; //\n\u000c  x=2;\nif(x!==5){throw new Test262Error(\"bad\"+(x));}" = none := by kernel_rfl
example : inspect false "if(\"\u000b- \" !== \"\\u000B-\\u00a0\"){throw\nnew Test262Error(\"space\");}" = none := by kernel_rfl
example : inspect false "if(\"\u000b- \" !== \"\\u000B-\"){throw new Test262Error(\"space\");}" = some false := by kernel_rfl
example : inspect true "eval(\"/*\\u00a0*/\");var x=99;eval(\"//\\u000B\\nx=0;\");if(x!==99){throw new Test262Error(\"comment\"+(x));}" = some false := by kernel_rfl
example : inspect true "eval(\"/*\\u00a0\");var x=99;eval(\"//\\u000Bx=0;\");if(x!==99){throw new Test262Error(\"comment\"+(x));}" = some false := by kernel_rfl
example : inspect true "assert.throws(SyntaxError,function(){eval(\"var\\u00A0x;\");});" = some false := by kernel_rfl
example : inspect true "assert.throws(SyntaxError,function(){eval(\"var\\uD800x;\");});" = some false := by kernel_rfl
example : inspect true "assert.throws(SyntaxError,function(){eval(\"if((\");});" = some false := by kernel_rfl
example : inspect false "if(eval(\"'\\u00a0ok'\")!==\"\\u00a0ok\"){throw new Test262Error(\"text\");}" = some false := by kernel_rfl
example : inspect true "var x=5; //\u000c  x=2;\nif(x!==5){throw new Test262Error(\"bad\"+(x));}" = some false := by kernel_rfl
example : inspect true "if(eval(\"'\\u00a0ok';x=2;\")!==\"\\u00a0ok\"){throw new Test262Error(\"text\");}" = some false := by kernel_rfl
example : inspect true "if(eval(\"'\\u00a0ok'\")!==\"\\u00a0ok\"){throw new Test262Error(\"text\");}y=1;" = none := by kernel_rfl
example : inspect true "if(eval(\"'\\u00a0ok'\")!==\"\\u00a0ok\"){throw new Test262Error(\"text\");}if(eval(\"'\\u00a0ok'\")!==\"\\u00a0ok\"){throw new Test262Error(\"text\");}" = some true := by kernel_rfl

end JsProof.Test262.WhiteScript.Tests

#print axioms JsProof.Test262.WhiteLex.Token
#print axioms JsProof.Test262.WhiteLex.Tokens
#print axioms JsProof.Test262.WhiteLex.takeBytes
#print axioms JsProof.Test262.WhiteLex.takeBytes_iff
#print axioms JsProof.Test262.WhiteLex.exactSpelling
#print axioms JsProof.Test262.WhiteLex.spelling_iff
#print axioms JsProof.Test262.WhiteLex.different
#print axioms JsProof.Test262.WhiteLex.part
#print axioms JsProof.Test262.WhiteLex.emit
#print axioms JsProof.Test262.WhiteLex.scan
#print axioms JsProof.Test262.WhiteLex.Scanned
#print axioms JsProof.Test262.WhiteLex.sound
#print axioms JsProof.Test262.WhiteLex.Scanned.deterministic
#print axioms JsProof.Test262.WhiteLex.tokenize
#print axioms JsProof.Test262.WhiteLex.lex
#print axioms JsProof.Test262.WhiteLex.scanned
#print axioms JsProof.Test262.WhiteLex.bmp
#print axioms JsProof.Test262.WhiteLex.fromText
#print axioms JsProof.Test262.WhiteLex.nested
#print axioms JsProof.Test262.WhiteLex.take
#print axioms JsProof.Test262.WhiteLex.string
#print axioms JsProof.Test262.WhiteLex.mark
#print axioms JsProof.Test262.WhiteLex.rawResult
#print axioms JsProof.Test262.WhiteLex.Contexts
#print axioms JsProof.Test262.WhiteLex.table
#print axioms JsProof.Test262.WhiteLex.contexts
#print axioms JsProof.Test262.WhiteLex.distinguish
#print axioms JsProof.Test262.WhiteScript.key
#print axioms JsProof.Test262.WhiteScript.number
#print axioms JsProof.Test262.WhiteScript.Variable
#print axioms JsProof.Test262.WhiteScript.declared
#print axioms JsProof.Test262.WhiteScript.FreshRun
#print axioms JsProof.Test262.WhiteScript.setX
#print axioms JsProof.Test262.WhiteScript.EmptyBody
#print axioms JsProof.Test262.WhiteScript.invalidName
#print axioms JsProof.Test262.WhiteScript.Invalid
#print axioms JsProof.Test262.WhiteScript.lexical_error
#print axioms JsProof.Test262.WhiteScript.Pair
#print axioms JsProof.Test262.WhiteScript.Pair.agrees
#print axioms JsProof.Test262.WhiteScript.Pair.Checked
#print axioms JsProof.Test262.WhiteScript.Pair.checked
#print axioms JsProof.Test262.WhiteScript.checked_all
#print axioms JsProof.Test262.WhiteScript.Program
#print axioms JsProof.Test262.WhiteScript.approved
#print axioms JsProof.Test262.WhiteScript.EmptyEval
#print axioms JsProof.Test262.WhiteScript.Observed
#print axioms JsProof.Test262.WhiteScript.approved_iff
#print axioms JsProof.Test262.WhiteScript.lex
#print axioms JsProof.Test262.WhiteScript.numberLit
#print axioms JsProof.Test262.WhiteScript.failBranch
#print axioms JsProof.Test262.WhiteScript.declaration
#print axioms JsProof.Test262.WhiteScript.compareX
#print axioms JsProof.Test262.WhiteScript.assigned
#print axioms JsProof.Test262.WhiteScript.direct
#print axioms JsProof.Test262.WhiteScript.comments
#print axioms JsProof.Test262.WhiteScript.checkedPair
#print axioms JsProof.Test262.WhiteScript.comparisons
#print axioms JsProof.Test262.WhiteScript.syntaxError
#print axioms JsProof.Test262.WhiteScript.parse
#print axioms JsProof.Test262.WhiteScript.Pass
#print axioms JsProof.Test262.WhiteScript.verified
#print axioms JsProof.Test262.WhiteScript.Pass.replay
#print axioms JsProof.Test262.WhiteScript.Pass.source
