import Test262MathDual
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.MathDual.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : (left true .negZero).sameValue (right true .negZero) = true := by kernel_rfl
example : left false .nan = .nan := by kernel_rfl
example : right true .posInfinity = .posInfinity := by kernel_rfl
example : tenth 0 = .posZero := by kernel_rfl
example : Walk true 10 (-10) none 20 (some (tenth 9)) :=
  ((approved_iff (p:=⟨true,10⟩)).mp rfl).executed

example : inspect "for(var i=-3;i<3;i++){var x=i/10.0; assert.sameValue(Math.ceil(x),-Math.floor(-x),\"dual\");}" = some true := by kernel_rfl
example : inspect "for(var i=-4;i<4;i++){var x=i/10;assert.sameValue(-Math.ceil(-x),Math.floor(x),\"other\");}" = some true := by kernel_rfl
example : inspect "for(var i=-3;i<4;i++){var x=i/10.0; assert.sameValue(Math.ceil(x),-Math.floor(-x),\"dual\");}" = none := by kernel_rfl
example : inspect "for(var i=-4;i<=4;i++){var x=i/10;assert.sameValue(-Math.ceil(-x),Math.floor(x),\"other\");}" = none := by kernel_rfl
example : inspect "for(var i=-3;i<3;i/*\n*/++){var x=i/10.0; assert.sameValue(Math.ceil(x),-Math.floor(-x),\"dual\");}" = none := by kernel_rfl
example : inspect "for(var i=-3;i<3;i++){var x=i/100; assert.sameValue(Math.ceil(x),-Math.floor(-x),\"dual\");}" = none := by kernel_rfl
example : inspect "for(var i=-3;i<3;i++){var x=i/10.0; assert.sameValue(Math.ceil(x),-Math.floor(x),\"dual\");}" = none := by kernel_rfl
example : inspect "for(var i=-4;i<4;i++){var x=i/10;assert.sameValue(-Math.round(-x),Math.floor(x),\"other\");}" = none := by kernel_rfl
example : inspect "for(var i=-0;i<0;i++){var x=i/10;assert.sameValue(-Math.ceil(-x),Math.floor(x),\"other\");}" = some false := by kernel_rfl
example : inspect "for(var i=-9007199254740993;i<9007199254740993;i++){var x=i/10;assert.sameValue(-Math.ceil(-x),Math.floor(x),\"other\");}" = some false := by kernel_rfl

end JsProof.Test262.MathDual.Tests

#print axioms JsProof.Test262.MathDual.Small
#print axioms JsProof.Test262.MathDual.within
#print axioms JsProof.Test262.MathDual.int_code
#print axioms JsProof.Test262.MathDual.units
#print axioms JsProof.Test262.MathDual.finite
#print axioms JsProof.Test262.MathDual.numeric
#print axioms JsProof.Test262.MathDual.sign
#print axioms JsProof.Test262.MathDual.scaled_sign
#print axioms JsProof.Test262.MathDual.addition_sign
#print axioms JsProof.Test262.MathDual.exact_add
#print axioms JsProof.Test262.MathDual.tenth
#print axioms JsProof.Test262.MathDual.scaled
#print axioms JsProof.Test262.MathDual.divided
#print axioms JsProof.Test262.MathDual.rounded
#print axioms JsProof.Test262.MathDual.tenth_div
#print axioms JsProof.Test262.MathDual.sign_change
#print axioms JsProof.Test262.MathDual.dual
#print axioms JsProof.Test262.MathDual.converse
#print axioms JsProof.Test262.MathDual.left
#print axioms JsProof.Test262.MathDual.right
#print axioms JsProof.Test262.MathDual.Compared
#print axioms JsProof.Test262.MathDual.compared
#print axioms JsProof.Test262.MathDual.Iteration
#print axioms JsProof.Test262.MathDual.iteration
#print axioms JsProof.Test262.MathDual.Walk
#print axioms JsProof.Test262.MathDual.Walk.unique
#print axioms JsProof.Test262.MathDual.last
#print axioms JsProof.Test262.MathDual.walk
#print axioms JsProof.Test262.MathDual.Tokens
#print axioms JsProof.Test262.MathDual.lex
#print axioms JsProof.Test262.MathDual.Program
#print axioms JsProof.Test262.MathDual.arm
#print axioms JsProof.Test262.MathDual.comparison
#print axioms JsProof.Test262.MathDual.parse
#print axioms JsProof.Test262.MathDual.approved
#print axioms JsProof.Test262.MathDual.Runs
#print axioms JsProof.Test262.MathDual.approved_iff
#print axioms JsProof.Test262.MathDual.Pass
#print axioms JsProof.Test262.MathDual.verified
#print axioms JsProof.Test262.MathDual.Pass.replay
#print axioms JsProof.Test262.MathDual.Pass.iterations
