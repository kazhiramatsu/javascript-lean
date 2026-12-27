import Test262RadixScript
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.NumberRadix.Boundary

theorem missingDecimal : probe r#"assert.sameValue(1.toString(),"1");"# = none := by kernel_rfl

theorem badEscape : probe r#"assert.sameValue(7..toString(08),"7");"# = none := by kernel_rfl

theorem unexpectedArg : probe r#"assert.sameValue(0..toString(8,2),"0");"# = none := by kernel_rfl

theorem extra : probe r#"assert.sameValue((7).toString(),"7");0;"# = none := by kernel_rfl

theorem lineBreak : probe r#"assert.throws(RangeError,()
=>{0..toString(1);});"# = none := by kernel_rfl

theorem movedSentinel : probe r#"try{var output=Infinity.toString(0);throw
new Test262Error("bad");}catch(err){}"# = none := by kernel_rfl

theorem heldReceiver : probe r#"assert.sameValue(-1..toString(),"-1");"# = none := by kernel_rfl

theorem wrapperSubtype : probe r#"assert.sameValue((new Boolean()).toString(),"false");"# = none := by kernel_rfl

theorem unsupportedBase : probe r#"assert.sameValue((new Number()).toString({}),"0");"# = none := by kernel_rfl

end JsProof.Test262.NumberRadix.Boundary

#print axioms JsProof.Test262.NumberRadix.Boundary.missingDecimal
#print axioms JsProof.Test262.NumberRadix.Boundary.badEscape
#print axioms JsProof.Test262.NumberRadix.Boundary.unexpectedArg
#print axioms JsProof.Test262.NumberRadix.Boundary.extra
#print axioms JsProof.Test262.NumberRadix.Boundary.lineBreak
#print axioms JsProof.Test262.NumberRadix.Boundary.movedSentinel
#print axioms JsProof.Test262.NumberRadix.Boundary.heldReceiver
#print axioms JsProof.Test262.NumberRadix.Boundary.wrapperSubtype
#print axioms JsProof.Test262.NumberRadix.Boundary.unsupportedBase
