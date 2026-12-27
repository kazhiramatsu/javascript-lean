import Test262RadixPoisonRead
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.NumberRadix.Poison.Controls

theorem poison_once : probe r#"var bomb={valueOf(){throw new Test262Error();}};assert.throws(Test262Error,()=>{(7).toString(bomb);});"# = some true := by kernel_rfl

theorem poison_prototype : probe r#"var bomb={valueOf(){throw new Test262Error();}};assert.throws(Test262Error,()=>{Number.prototype.toString(bomb);});"# = some true := by kernel_rfl

theorem poison_boxed : probe r#"var bomb={valueOf(){throw new Test262Error();}};assert.throws(Test262Error,()=>{(new Number(7)).toString(bomb);});"# = some true := by kernel_rfl

theorem poison_repeat : probe r#"var bomb={valueOf(){throw new Test262Error();}};assert.throws(Test262Error,()=>{(7).toString(bomb);});assert.throws(Test262Error,()=>{(-0).toString(bomb);});assert.throws(Test262Error,()=>{Number.NEGATIVE_INFINITY.toString(bomb);});"# = some true := by kernel_rfl

theorem poison_wrong : probe r#"var bomb={valueOf(){throw new Test262Error();}};assert.throws(TypeError,()=>{(7).toString(bomb);});"# = some false := by kernel_rfl

theorem poison_late : probe r#"var bomb={valueOf(){throw new Test262Error();}};assert.throws(Test262Error,()=>{(7).toString(bomb);});assert.throws(RangeError,()=>{(7).toString(bomb);});"# = some false := by kernel_rfl

end JsProof.Test262.NumberRadix.Poison.Controls

#print axioms JsProof.Test262.NumberRadix.Poison.Controls.poison_once
#print axioms JsProof.Test262.NumberRadix.Poison.Controls.poison_prototype
#print axioms JsProof.Test262.NumberRadix.Poison.Controls.poison_boxed
#print axioms JsProof.Test262.NumberRadix.Poison.Controls.poison_repeat
#print axioms JsProof.Test262.NumberRadix.Poison.Controls.poison_wrong
#print axioms JsProof.Test262.NumberRadix.Poison.Controls.poison_late
