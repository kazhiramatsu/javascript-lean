import Test262WordTable
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.WordTable.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "var a=1;" = some true := by kernel_rfl
example : inspect "var c=1; var c=1; var assert=1;" = some true := by kernel_rfl
example : inspect "var toString = 1; var valueOf=1;" = some true := by kernel_rfl
example : inspect "var forbid=01;" = none := by kernel_rfl
example : inspect "var e=2;" = none := by kernel_rfl
example : inspect "var a=1;var public = 1;" = some false := by kernel_rfl
example : inspect "var undefined=1;" = some false := by kernel_rfl
example : inspect "var this=1;" = some false := by kernel_rfl
example : inspect "var deleted=1;assert(1)" = none := by kernel_rfl
example : inspect "" = some false := by kernel_rfl
example : inspect "var while=1;" = some false := by kernel_rfl

end JsProof.Test262.WordTable.Tests

#print axioms JsProof.Test262.WordTable.Existing
#print axioms JsProof.Test262.WordTable.Suitable
#print axioms JsProof.Test262.WordTable.Ready
#print axioms JsProof.Test262.WordTable.Preserves
#print axioms JsProof.Test262.WordTable.Declared
#print axioms JsProof.Test262.WordTable.Assigned
#print axioms JsProof.Test262.WordTable.Known
#print axioms JsProof.Test262.WordTable.one
#print axioms JsProof.Test262.WordTable.entered
#print axioms JsProof.Test262.WordTable.initialized
#print axioms JsProof.Test262.WordTable.seed
#print axioms JsProof.Test262.WordTable.common
#print axioms JsProof.Test262.WordTable.Evaluated
#print axioms JsProof.Test262.WordTable.effect
#print axioms JsProof.Test262.WordTable.replaced
#print axioms JsProof.Test262.WordTable.lex
#print axioms JsProof.Test262.WordTable.scanned
#print axioms JsProof.Test262.WordTable.Program
#print axioms JsProof.Test262.WordTable.parse
#print axioms JsProof.Test262.WordTable.available
#print axioms JsProof.Test262.WordTable.valid
#print axioms JsProof.Test262.WordTable.approved
#print axioms JsProof.Test262.WordTable.valid_append
#print axioms JsProof.Test262.WordTable.Entries
#print axioms JsProof.Test262.WordTable.Entries.merge
#print axioms JsProof.Test262.WordTable.checked
#print axioms JsProof.Test262.WordTable.Observed
#print axioms JsProof.Test262.WordTable.Pass
#print axioms JsProof.Test262.WordTable.verified
#print axioms JsProof.Test262.WordTable.Pass.replay
