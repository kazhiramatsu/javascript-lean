import Test262NumericInput
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.NumericInput.Tests

open JsProof.Values JsProof.Objects



def source (profile : Profile) (s : String) : Option Bool :=
  ((lex s).toOption.bind parse).map (approved profile)
def directCase := "assert.sameValue(isNaN([NaN]),true,\"sample\");assert.sameValue(isNaN([Infinity]),false,\"sample\");assert.sameValue(isNaN([1]),false,\"sample\");assert.sameValue(isNaN(1.e-7),false,\"sample\");assert.sameValue(isNaN(-0),false,\"sample\");assert.sameValue(isNaN('1e'),true,\"sample\");assert.sameValue(isNaN(),true,\"sample\");"
def literalCase := "assert.sameValue(isFinite(),false,\"sample\");assert.sameValue(isFinite('1e42'),true,\"sample\");assert.sameValue(isFinite(null),true,\"sample\");assert.sameValue(isFinite(undefined),false,\"sample\");assert.sameValue(isFinite(false),true,\"sample\");assert.sameValue(isFinite(-Infinity),false,\"sample\");"
def helperCase := "NaNs.forEach(function(v,i){assert.sameValue(isNaN(v),true,'\\x76alue on position: '+i);});"
def powerCase := "assert.sameValue(isFinite(-Math.pow(2,53)),true,\"sample\");assert.sameValue(isFinite(-1e42),true,\"sample\");assert.sameValue(isFinite(0.000001),true,\"sample\");assert.sameValue(isFinite(Math.pow(2,53)),true,\"sample\");"
example : source .direct directCase = some true := by kernel_rfl
example : source .direct literalCase = some true := by kernel_rfl
example : source .helper helperCase = some true := by kernel_rfl
example : source .power powerCase = some true := by kernel_rfl
example : source .direct helperCase = some false := by kernel_rfl
example : source .direct powerCase = some false := by kernel_rfl
example : source .power directCase = some false := by kernel_rfl
example : source .helper directCase = some false := by kernel_rfl
example : source .direct "assert.sameValue(isNaN([1]),true,'wrong');" = some false := by kernel_rfl
example : source .direct "assert.sameValue(isNaN(1e),true,'wrong');" = none := by kernel_rfl
example : source .direct "assert.sameValue(isNaN('1e'),true,'ok');" = some true := by kernel_rfl
#guard source .direct (directCase.replace "[1]" "[0]") != some true
#guard source .direct (directCase.replace "[1]" "[1,,]") != some true
#guard source .direct (directCase.replace "[1]" "[1,2]") != some true
#guard source .direct (directCase.replace "NaN]" "Symbol.toPrimitive]") != some true
#guard source .direct (directCase.replace "'1e'" "'1'") != some true
#guard source .direct (directCase.replace "1.e-7" "1.e-") != some true
#guard source .direct (directCase.replace "isNaN(" "new isNaN(") != some true
#guard source .direct (literalCase.replace "null" "NaN") != some true
#guard source .direct (literalCase.replace "-Infinity" "0") != some true
#guard source .direct (literalCase.replace "1e42" "1_e42") != some true
#guard source .power (powerCase.replace "53" "54") != some true
#guard source .power (powerCase.replace "Math.pow" "host") != some true
#guard source .power (powerCase.replace "1e42" "01e42") != some true
#guard source .power (powerCase.replace "1e42" "1e42i") != some true
#guard source .helper (helperCase.replace "true" "false") != some true
#guard source .helper (helperCase.replace "NaNs." "Values.") != some true
#guard source .helper (helperCase.replace "isNaN(v)" "isNaN(i)") != some true
#guard source .helper (helperCase.replace "position: " "value= ") != some true
#guard source .helper (helperCase.replace "+i" "-i") != some true
#guard source .helper (helperCase.replace "forEach" "map") != some true
#guard source .direct (directCase ++ "throw 1;") == none
#guard source .direct ("var isNaN; " ++ directCase) == none
#guard source .direct (directCase ++ literalCase) == none


end JsProof.Test262.NumericInput.Tests

#print axioms JsProof.Test262.NumericInput.Store
#print axioms JsProof.Test262.NumericInput.Lane
#print axioms JsProof.Test262.NumericInput.Lane.n
#print axioms JsProof.Test262.NumericInput.Lane.text
#print axioms JsProof.Test262.NumericInput.singleton
#print axioms JsProof.Test262.NumericInput.never
#print axioms JsProof.Test262.NumericInput.read
#print axioms JsProof.Test262.NumericInput.base
#print axioms JsProof.Test262.NumericInput.codec
#print axioms JsProof.Test262.NumericInput.join
#print axioms JsProof.Test262.NumericInput.callable
#print axioms JsProof.Test262.NumericInput.dispatch
#print axioms JsProof.Test262.NumericInput.conversion
#print axioms JsProof.Test262.NumericInput.ops
#print axioms JsProof.Test262.NumericInput.Joined
#print axioms JsProof.Test262.NumericInput.joined
#print axioms JsProof.Test262.NumericInput.from_array
#print axioms JsProof.Test262.NumericInput.empty
#print axioms JsProof.Test262.NumericInput.nonNumeric
#print axioms JsProof.Test262.NumericInput.roster
#print axioms JsProof.Test262.NumericInput.roster_eval
#print axioms JsProof.Test262.NumericInput.callback
#print axioms JsProof.Test262.NumericInput.callback_enter
#print axioms JsProof.Test262.NumericInput.Traversal
#print axioms JsProof.Test262.NumericInput.traversal
#print axioms JsProof.Test262.NumericInput.Loop
#print axioms JsProof.Test262.NumericInput.executed
#print axioms JsProof.Test262.NumericInput.Argument
#print axioms JsProof.Test262.NumericInput.Argument.conditional
#print axioms JsProof.Test262.NumericInput.signed
#print axioms JsProof.Test262.NumericInput.Argument.input
#print axioms JsProof.Test262.NumericInput.Argument.store
#print axioms JsProof.Test262.NumericInput.Probe
#print axioms JsProof.Test262.NumericInput.accepts
#print axioms JsProof.Test262.NumericInput.Tested
#print axioms JsProof.Test262.NumericInput.primitive_clean
#print axioms JsProof.Test262.NumericInput.accepts_iff
#print axioms JsProof.Test262.NumericInput.reference
#print axioms JsProof.Test262.NumericInput.approximation
#print axioms JsProof.Test262.NumericInput.reference_finite
#print axioms JsProof.Test262.NumericInput.signed_reference
#print axioms JsProof.Test262.NumericInput.universal
#print axioms JsProof.Test262.NumericInput.nan_counter
#print axioms JsProof.Test262.NumericInput.Profile
#print axioms JsProof.Test262.NumericInput.Program
#print axioms JsProof.Test262.NumericInput.Program.profile
#print axioms JsProof.Test262.NumericInput.lex
#print axioms JsProof.Test262.NumericInput.Read.Terms
#print axioms JsProof.Test262.NumericInput.Read.Parser
#print axioms JsProof.Test262.NumericInput.Read.unsigned
#print axioms JsProof.Test262.NumericInput.Read.argument
#print axioms JsProof.Test262.NumericInput.Read.value
#print axioms JsProof.Test262.NumericInput.Read.row
#print axioms JsProof.Test262.NumericInput.Read.rows
#print axioms JsProof.Test262.NumericInput.Read.examples
#print axioms JsProof.Test262.NumericInput.parse
#print axioms JsProof.Test262.NumericInput.check
#print axioms JsProof.Test262.NumericInput.Effects
#print axioms JsProof.Test262.NumericInput.check_iff
#print axioms JsProof.Test262.NumericInput.approved
#print axioms JsProof.Test262.NumericInput.Runs
#print axioms JsProof.Test262.NumericInput.approved_iff
#print axioms JsProof.Test262.NumericInput.conditional_mem
#print axioms JsProof.Test262.NumericInput.unconditional
#print axioms JsProof.Test262.NumericInput.Pass
#print axioms JsProof.Test262.NumericInput.verified
#print axioms JsProof.Test262.NumericInput.Pass.replay
#print axioms JsProof.Test262.NumericInput.Pass.certain
