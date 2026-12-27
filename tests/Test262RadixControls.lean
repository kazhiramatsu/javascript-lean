import Test262RadixScript
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.NumberRadix.Controls

theorem dot : probe r#"assert.sameValue(9..toString(10),"9");"# = some true := by kernel_rfl

theorem letter : probe r#"assert.sameValue((10).toString(11),"a");"# = some true := by kernel_rfl

theorem lastDigit : probe r#"assert.sameValue((new Number(-35)).toString(36),"-z");"# = some true := by kernel_rfl

theorem undefinedBase : probe r#"assert.sameValue((new Number(7)).toString(undefined),"7","decimal");"# = some true := by kernel_rfl

theorem prototypeZero : probe r#"assert.sameValue(Number.prototype.toString(3),"0");"# = some true := by kernel_rfl

theorem invalid : probe r#"assert.throws(RangeError,()=>{NaN.toString(37);});"# = some true := by kernel_rfl

theorem low : probe r#"assert.throws(RangeError,()=>{5..toString(1);});"# = some true := by kernel_rfl

theorem zeroSign : probe r#"assert.sameValue((new Number(-0)).toString(5),"0");"# = some true := by kernel_rfl

theorem negativeInfinity : probe r#"assert.sameValue((new Number(Number.NEGATIVE_INFINITY)).toString(7),"-Infinity");"# = some true := by kernel_rfl

theorem fraction : probe r#"assert.sameValue((1).toString(2.75),"1");"# = some true := by kernel_rfl

theorem sentinel : probe r#"try{var temp=(new Number(6)).toString(null);throw new Test262Error("should not run");}catch(oops){}"# = some true := by kernel_rfl

theorem wrongLetter : probe r#"assert.sameValue((new Number(31)).toString(32),"V");"# = some false := by kernel_rfl

theorem wrongSign : probe r#"assert.sameValue((-0).toString(),"-0");"# = some false := by kernel_rfl

theorem noThrow : probe r#"assert.throws(RangeError,()=>{0..toString(36);});"# = some false := by kernel_rfl

end JsProof.Test262.NumberRadix.Controls

#print axioms JsProof.Test262.NumberRadix.Controls.dot
#print axioms JsProof.Test262.NumberRadix.Controls.letter
#print axioms JsProof.Test262.NumberRadix.Controls.lastDigit
#print axioms JsProof.Test262.NumberRadix.Controls.undefinedBase
#print axioms JsProof.Test262.NumberRadix.Controls.prototypeZero
#print axioms JsProof.Test262.NumberRadix.Controls.invalid
#print axioms JsProof.Test262.NumberRadix.Controls.low
#print axioms JsProof.Test262.NumberRadix.Controls.zeroSign
#print axioms JsProof.Test262.NumberRadix.Controls.negativeInfinity
#print axioms JsProof.Test262.NumberRadix.Controls.fraction
#print axioms JsProof.Test262.NumberRadix.Controls.sentinel
#print axioms JsProof.Test262.NumberRadix.Controls.wrongLetter
#print axioms JsProof.Test262.NumberRadix.Controls.wrongSign
#print axioms JsProof.Test262.NumberRadix.Controls.noThrow
