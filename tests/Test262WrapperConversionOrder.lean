import Test262WrapperConversion
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WrapperConversion.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem order_original : checked r#"let reads=0; let calls=0; let provider=()=>{ ++calls; return 123; }; Object.defineProperty(Symbol.prototype,"valueOf",{get:()=>{ ++reads; return provider; }}); assert.throws(TypeError,()=>{+Object(Symbol());}); assert.sameValue(reads,0);"# = some true := by kernel_rfl

theorem order_both : checked r#"assert(delete Symbol.prototype[Symbol.toPrimitive]); let reads=0; let calls=0; let provider=()=>{ ++calls; return 123; }; Object.defineProperty(Symbol.prototype,"valueOf",{get:()=>{ ++reads; return provider; }}); assert(Object(Symbol())==123); assert.sameValue(reads,1); assert.sameValue(calls,1);"# = some true := by kernel_rfl

theorem order_string : checked r#"assert(delete Symbol.prototype[Symbol.toPrimitive]); let reads=0; let calls=0; let provider=()=>{ ++calls; return 123; }; Object.defineProperty(Symbol.prototype,"valueOf",{get:()=>{ ++reads; return provider; }}); assert.sameValue("".concat(Object(Symbol())), "Symbol()"); assert.sameValue(reads,0);"# = some true := by kernel_rfl

theorem order_null : checked r#"assert(delete Symbol.prototype[Symbol.toPrimitive]); let reads=0; let calls=0; let provider=()=>{ ++calls; return 123; }; Object.defineProperty(Symbol.prototype,"valueOf",{get:()=>{ ++reads; return provider; }}); provider=null; assert.sameValue(+Object(Symbol()),NaN); assert.sameValue(reads,1); assert.sameValue(calls,0);"# = some true := by kernel_rfl

theorem order_throw : checked r#"assert(delete Symbol.prototype[Symbol.toPrimitive]); let reads=0; let calls=0; let provider=()=>{ ++calls; return 123; }; Object.defineProperty(Symbol.prototype,"valueOf",{get:()=>{ ++reads; return provider; }}); provider=function(){ throw new Test262Error(); }; assert.throws(Test262Error,()=>{Object(Symbol())/0;}); assert.sameValue(reads,1); assert.sameValue(calls,0);"# = some true := by kernel_rfl

theorem order_overshoot : checked r#"assert(delete Symbol.prototype[Symbol.toPrimitive]); let reads=0; let calls=0; let provider=()=>{ ++calls; return 123; }; Object.defineProperty(Symbol.prototype,"valueOf",{get:()=>{ ++reads; return provider; }}); assert(Object(Symbol())==123); assert.sameValue(reads,2);"# = some false := by kernel_rfl

theorem order_missing : checked r#"assert(delete Symbol.prototype[Symbol.toPrimitive]); let reads=0; let calls=0; let provider=()=>{ ++calls; return 123; }; Object.defineProperty(Symbol.prototype,"valueOf",{get:()=>{ ++reads; return provider; }}); provider=undefined; assert.sameValue(+Object(Symbol()),NaN); assert.sameValue(calls,1);"# = some false := by kernel_rfl

theorem order_wrong_throw : checked r#"assert(delete Symbol.prototype[Symbol.toPrimitive]); let reads=0; let calls=0; let provider=()=>{ ++calls; return 123; }; Object.defineProperty(Symbol.prototype,"valueOf",{get:()=>{ ++reads; return provider; }}); provider=function(){ throw new Test262Error(); }; assert.throws(TypeError,()=>{Object(Symbol())!=123;});"# = some false := by kernel_rfl

theorem order_early : checked r#"let reads=0; let calls=0; let provider=()=>{ ++calls; return 123; }; Object.defineProperty(Symbol.prototype,"valueOf",{get:()=>{ ++reads; return provider; }}); assert.throws(TypeError,()=>{+Object(Symbol());}); assert.sameValue(reads,1);"# = some false := by kernel_rfl

end JsProof.Test262.WrapperConversion.Controls

#print axioms JsProof.Test262.WrapperConversion.Controls.order_original
#print axioms JsProof.Test262.WrapperConversion.Controls.order_both
#print axioms JsProof.Test262.WrapperConversion.Controls.order_string
#print axioms JsProof.Test262.WrapperConversion.Controls.order_null
#print axioms JsProof.Test262.WrapperConversion.Controls.order_throw
#print axioms JsProof.Test262.WrapperConversion.Controls.order_overshoot
#print axioms JsProof.Test262.WrapperConversion.Controls.order_missing
#print axioms JsProof.Test262.WrapperConversion.Controls.order_wrong_throw
#print axioms JsProof.Test262.WrapperConversion.Controls.order_early
