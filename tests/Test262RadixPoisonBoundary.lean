import Test262RadixPoisonRead
import Test262Reflexivity

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.NumberRadix.Poison.Boundary

theorem poison_empty : probe r#"var bomb={valueOf(){throw new Test262Error();}};"# = some false := by kernel_rfl

theorem poison_other : probe r#"var bomb={valueOf(){throw new Test262Error();}};assert.throws(Test262Error,()=>{(7).toString(radix);});"# = none := by kernel_rfl

theorem poison_breakThrow : probe r#"var bomb={valueOf(){throw
new Test262Error();}};assert.throws(Test262Error,()=>{(7).toString(bomb);});"# = none := by kernel_rfl

theorem poison_breakArrow : probe r#"var bomb={valueOf(){throw new Test262Error();}};assert.throws(Test262Error,()
=>{(7).toString(bomb);});"# = none := by kernel_rfl

theorem poison_conversion : probe r#"var bomb={toString(){throw new Test262Error();}};assert.throws(Test262Error,()=>{(7).toString(bomb);});"# = none := by kernel_rfl

theorem poison_global : probe r#"var Number={valueOf(){throw new Test262Error();}};assert.throws(Test262Error,()=>{(7).toString(Number);});"# = none := by kernel_rfl

theorem poison_caught : probe r#"var bomb={valueOf(){return new Test262Error();}};assert.throws(Test262Error,()=>{(7).toString(bomb);});"# = none := by kernel_rfl

theorem poison_endOfInput : probe r#"var bomb={valueOf(){throw new Test262Error();}};assert.throws(Test262Error,()=>{(7).toString(bomb);});bomb.foo();"# = none := by kernel_rfl

end JsProof.Test262.NumberRadix.Poison.Boundary

#print axioms JsProof.Test262.NumberRadix.Poison.Boundary.poison_empty
#print axioms JsProof.Test262.NumberRadix.Poison.Boundary.poison_other
#print axioms JsProof.Test262.NumberRadix.Poison.Boundary.poison_breakThrow
#print axioms JsProof.Test262.NumberRadix.Poison.Boundary.poison_breakArrow
#print axioms JsProof.Test262.NumberRadix.Poison.Boundary.poison_conversion
#print axioms JsProof.Test262.NumberRadix.Poison.Boundary.poison_global
#print axioms JsProof.Test262.NumberRadix.Poison.Boundary.poison_caught
#print axioms JsProof.Test262.NumberRadix.Poison.Boundary.poison_endOfInput
