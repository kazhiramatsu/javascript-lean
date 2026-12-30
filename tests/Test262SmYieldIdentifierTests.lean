import Test262SmYieldIdentifier
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmYieldIdentifier.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : divide (initial ⟨1,[],[],9,3,2,1,false,true,true⟩) "yield" "a" =
    some (.ofNat 3) := by kernel_rfl
example : divide (initial ⟨1,[],[],1,0,2,1,false,true,true⟩) "yield" "a" =
    some .posInfinity := by kernel_rfl
example : divide (initial ⟨1,[],[],0,0,2,1,false,true,true⟩) "yield" "a" =
    some .nan := by kernel_rfl
example : inspect "var BUGNUMBER=84;var summary='divide'+' two';var yield=9,a=2,b=8,g=4;var yieldParsedAsIdentifier=false;yield\n/a;yieldParsedAsIdentifier=true;b/g;assert.sameValue(yieldParsedAsIdentifier,true);" = some true := by kernel_rfl
example : inspect "var BUGNUMBER=84;var summary='divide'+' two';var yield=9,a=0,b=8,g=4;var yieldParsedAsIdentifier=false;yield/* ! */ /a;yieldParsedAsIdentifier=true;b/g;assert.sameValue(yieldParsedAsIdentifier,true);" = some true := by kernel_rfl
example : inspect "var BUGNUMBER=84;var summary='divide'+' two';var yield=9,a=2,b=8,g=4;var yieldParsedAsIdentifier=false;yield\n/a;yieldParsedAsIdentifier=true;b/g;assert.sameValue(yieldParsedAsIdentifier,false);" = some false := by kernel_rfl
example : inspect "var BUGNUMBER=84;var summary='divide'+' two';var yield=9,a=2,b=8,g=4;var yieldParsedAsIdentifier=false;yield\n/a;yieldParsedAsIdentifier=false;b/g;assert.sameValue(yieldParsedAsIdentifier,true);" = some false := by kernel_rfl
example : inspect "var BUGNUMBER=84;var summary='divide'+' two';var yield=9,a=2,b=8,g=4;var yieldParsedAsIdentifier=false;yield\n/a;yieldParsedAsIdentifier=true;b/=g;assert.sameValue(yieldParsedAsIdentifier,true);" = none := by kernel_rfl
example : inspect "var BUGNUMBER=84;var summary='divide'+' two';var yield=9,a=2,b=8,g=4;var yieldParsedAsIdentifier=false;yield//a;yieldParsedAsIdentifier=true;b/g;assert.sameValue(yieldParsedAsIdentifier,true);" = none := by kernel_rfl
example : inspect "var BUGNUMBER=84;var summary='divide'+' two';var yield=9,a=2,b=8,g=4;var yieldParsedAsIdentifier=false;yield/*a;yieldParsedAsIdentifier=true;b/g;assert.sameValue(yieldParsedAsIdentifier,true);" = none := by kernel_rfl
example : inspect "'use strict';var BUGNUMBER=84;var summary='divide'+' two';var yield=9,a=2,b=8,g=4;var yieldParsedAsIdentifier=false;yield\n/a;yieldParsedAsIdentifier=true;b/g;assert.sameValue(yieldParsedAsIdentifier,true);" = none := by kernel_rfl

end JsProof.Test262.SmYieldIdentifier.Tests

#print axioms JsProof.Test262.SmYieldIdentifier.lex
#print axioms JsProof.Test262.SmYieldIdentifier.Program
#print axioms JsProof.Test262.SmYieldIdentifier.Goal
#print axioms JsProof.Test262.SmYieldIdentifier.permits
#print axioms JsProof.Test262.SmYieldIdentifier.read
#print axioms JsProof.Test262.SmYieldIdentifier.parse
#print axioms JsProof.Test262.SmYieldIdentifier.strict_error
#print axioms JsProof.Test262.SmYieldIdentifier.slash_division
#print axioms JsProof.Test262.SmYieldIdentifier.slash_comment
#print axioms JsProof.Test262.SmYieldIdentifier.name
#print axioms JsProof.Test262.SmYieldIdentifier.initial
#print axioms JsProof.Test262.SmYieldIdentifier.numeric
#print axioms JsProof.Test262.SmYieldIdentifier.numeric_iff
#print axioms JsProof.Test262.SmYieldIdentifier.divide
#print axioms JsProof.Test262.SmYieldIdentifier.Division
#print axioms JsProof.Test262.SmYieldIdentifier.divided
#print axioms JsProof.Test262.SmYieldIdentifier.rounded
#print axioms JsProof.Test262.SmYieldIdentifier.Trace
#print axioms JsProof.Test262.SmYieldIdentifier.run
#print axioms JsProof.Test262.SmYieldIdentifier.Executes
#print axioms JsProof.Test262.SmYieldIdentifier.run_iff
#print axioms JsProof.Test262.SmYieldIdentifier.deterministic
#print axioms JsProof.Test262.SmYieldIdentifier.Runs
#print axioms JsProof.Test262.SmYieldIdentifier.approved
#print axioms JsProof.Test262.SmYieldIdentifier.approved_iff
#print axioms JsProof.Test262.SmYieldIdentifier.Pass
#print axioms JsProof.Test262.SmYieldIdentifier.verified
#print axioms JsProof.Test262.SmYieldIdentifier.strict_impossible
#print axioms JsProof.Test262.SmYieldIdentifier.Pass.replay
