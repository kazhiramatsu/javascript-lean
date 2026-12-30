import Test262Binary
import Test262Reflexivity

/-! Method constants preserve negative zero. Only a single assignment
to toString gets property reference syntax. Calls retain their receiver. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 25000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 1800000

namespace JsProof.Test262.BinaryScript.DeliveryChecks
open Objects Values

open JsProof.Test262.Runtime (Token Lexeme)

theorem negative {token s n} (read : Read.word s token = some (.literal (.primitive (.number n))))
    (a b : Bool) (rest : Tokens) :
    Read.delivery s (⟨.minus,a⟩ :: ⟨.word token,b⟩ :: rest) =
      some (.value (.primitive (.number n.negate)),rest) := by
  rw [Read.delivery,read]
  rfl

theorem equal_negation (n : Number) (h : World) :
    unary .negative (number n) h = done h (number n.negate) := rfl

theorem property (a b line : Bool) (t : Tokens) :
    Read.referenceTail "holder" (⟨.dot,a⟩::⟨.word "toString",b⟩::⟨.eq,line⟩::t) =
      some (.property "holder" "toString",⟨.eq,line⟩::t) := rfl

theorem call (a b c d : Bool) (t : Tokens) :
    Read.referenceTail "holder" (⟨.dot,a⟩::⟨.word "toString",b⟩::⟨.lp,c⟩::⟨.rp,d⟩::t) =
      none := rfl

def accepts (s : String) : Option Bool := do
  let ts ← (lexAll s).toOption
  let p ← parse false ts
  let q ← parse true ts
  pure (check false p && check true q)

example : accepts "function calcValue(){ return 7; }\nif (calcValue + 3 !== calcValue.toString() + 3) {throw new Test262Error('wrong');}" = some true := by kernel_rfl
example : accepts "function calcValue(){ return 7; }\ncalcValue.valueOf=function(){return -3;};if (calcValue + 1 !== -2) {throw new Test262Error('wrong');}" = some true := by kernel_rfl
example : accepts "function calcValue(){ return 7; }\ncalcValue.toString = function(){return 4;};if (2 + calcValue !== 6) {throw new Test262Error('wrong');}" = some true := by kernel_rfl
example : accepts "function calcValue(){ return 7; }\ncalcValue.valueOf=function(){return -3;};calcValue.toString=function(){return 14;};if (calcValue + 1 !== -2) {throw new Test262Error('wrong');}" = some true := by kernel_rfl
example : accepts "function calcValue(){ return 7; }\ncalcValue.toString=function(){return -0;};if (1/calcValue.toString() !== Number.NEGATIVE_INFINITY) {throw new Test262Error('wrong');}" = some true := by kernel_rfl
example : accepts "function neg(){ return -\n5; } assert.sameValue(neg(),-5);" = some true := by kernel_rfl
example : accepts "var holder={valueOf:function(){return -0;}}; assert.sameValue(+holder,-0);" = some true := by kernel_rfl
example : accepts "function calcValue(){ return 7; }\ncalcValue.toString\n= function(){return -8;};assert.sameValue(calcValue.toString(),-8);" = some true := by kernel_rfl
example : accepts "function calcValue(){ return 7; }\ncalcValue.valueOf=function(){return -3;};if (calcValue + 1 !== 4) {throw new Test262Error('wrong');}" = some false := by kernel_rfl
example : accepts "function calcValue(){ return 7; }\ncalcValue.toString = function(){return 4;};if (2 + calcValue !== 4) {throw new Test262Error('wrong');}" = some false := by kernel_rfl
example : accepts "function calcValue(){ return 7; }\ncalcValue.valueOf=function(){return -3;};calcValue.toString=function(){return 14;};if (calcValue + 1 !== 15) {throw new Test262Error('wrong');}" = some false := by kernel_rfl
example : accepts "function calcValue(){ return 7; }\ncalcValue.toString=function(){return -0;};if (1/calcValue.toString() !== Number.POSITIVE_INFINITY) {throw new Test262Error('wrong');}" = some false := by kernel_rfl
example : accepts "function calcValue(){ return 7; }\ncalcValue.valueOf=function(){return\n-3;};if (calcValue + 1 !== -2) {throw new Test262Error('wrong');}" = none := by kernel_rfl
example : accepts "function calcValue(){ return 7; }\ncalcValue.valueOf=function(){return /*\n*/ -3;};if (calcValue + 1 !== -2) {throw new Test262Error('wrong');}" = none := by kernel_rfl
example : accepts "function calcValue(){ return 7; }\ncalcValue.valueOf=function(){return -;};if (calcValue + 1 !== -2) {throw new Test262Error('wrong');}" = none := by kernel_rfl
example : accepts "function calcValue(){ return 7; }\ncalcValue.valueOf=function(){return --3;};if (calcValue + 1 !== -2) {throw new Test262Error('wrong');}" = none := by kernel_rfl
example : accepts "function calcValue(){ return 7; }\ncalcValue.valueOf=function(){return -calcValue;};if (calcValue + 1 !== -2) {throw new Test262Error('wrong');}" = none := by kernel_rfl
example : accepts "function calcValue(){ return 7; }\ncalcValue.valueOf=function(){return -3n;};if (calcValue + 1 !== -2) {throw new Test262Error('wrong');}" = none := by kernel_rfl
example : accepts "function calcValue(){ return 7; }\ncalcValue.toString() = function(){return 4;};if (2 + calcValue !== 6) {throw new Test262Error('wrong');}" = none := by kernel_rfl
example : accepts "function calcValue(){ return 7; }\ncalcValue.toString == function(){return 4;};if (2 + calcValue !== 6) {throw new Test262Error('wrong');}" = none := by kernel_rfl
example : accepts "function calcValue(){ return 7; }\ncalcValue.toString += function(){return 4;};if (2 + calcValue !== 6) {throw new Test262Error('wrong');}" = none := by kernel_rfl
example : accepts "function calcValue(){ return 7; }\ncalcValue.toString( = function(){return 4;};if (2 + calcValue !== 6) {throw new Test262Error('wrong');}" = none := by kernel_rfl

end JsProof.Test262.BinaryScript.DeliveryChecks
#print axioms JsProof.Test262.BinaryScript.Read.delivery
#print axioms JsProof.Test262.BinaryScript.Read.referenceTail
#print axioms JsProof.Test262.BinaryScript.DeliveryChecks.negative
#print axioms JsProof.Test262.BinaryScript.DeliveryChecks.equal_negation
#print axioms JsProof.Test262.BinaryScript.DeliveryChecks.property
#print axioms JsProof.Test262.BinaryScript.DeliveryChecks.call
#print axioms JsProof.Test262.BinaryScript.DeliveryChecks.accepts
