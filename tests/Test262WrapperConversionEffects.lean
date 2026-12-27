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

theorem effects_mixed : checked r#"assert(delete Symbol.prototype[Symbol.toPrimitive]); let reads=0; let calls=0; let provider=()=>{ ++calls; return 123; }; Object.defineProperty(Symbol.prototype,"valueOf",{get:()=>{ ++reads; return provider; }}); let loads=0; let passes=0; let emit=()=>{ ++passes; return "foo"; }; Object.defineProperty(Symbol.prototype,"toString",{get:()=>{ ++loads; return emit; }}); assert.sameValue(""+Object(Symbol()),"123"); assert.sameValue("".concat(Object(Symbol())),"foo"); assert.sameValue(reads,1); assert.sameValue(passes,1);"# = some true := by kernel_rfl

theorem effects_exhaust : checked r#"assert(delete Symbol.prototype[Symbol.toPrimitive]); let reads=0; let calls=0; let provider=()=>{ ++calls; return 123; }; Object.defineProperty(Symbol.prototype,"valueOf",{get:()=>{ ++reads; return provider; }}); let loads=0; let passes=0; let emit=()=>{ ++passes; return "foo"; }; Object.defineProperty(Symbol.prototype,"toString",{get:()=>{ ++loads; return emit; }}); provider=null; emit=undefined; assert.throws(TypeError,()=>{Number(Object(Symbol()));}); assert.sameValue(reads,1); assert.sameValue(loads,1);"# = some true := by kernel_rfl

theorem effects_fail : checked r#"assert(delete Symbol.prototype[Symbol.toPrimitive]); let reads=0; let calls=0; let provider=()=>{ ++calls; return 123; }; Object.defineProperty(Symbol.prototype,"valueOf",{get:()=>{ ++reads; return provider; }}); let loads=0; let passes=0; let emit=()=>{ ++passes; return "foo"; }; Object.defineProperty(Symbol.prototype,"toString",{get:()=>{ ++loads; return emit; }}); provider=function(){ throw new Test262Error(); }; assert.throws(Test262Error,()=>{Object(Symbol())/0;}); assert.sameValue(loads,0);"# = some true := by kernel_rfl

theorem effects_wrong : checked r#"assert(delete Symbol.prototype[Symbol.toPrimitive]); let reads=0; let calls=0; let provider=()=>{ ++calls; return 123; }; Object.defineProperty(Symbol.prototype,"valueOf",{get:()=>{ ++reads; return provider; }}); let loads=0; let passes=0; let emit=()=>{ ++passes; return "foo"; }; Object.defineProperty(Symbol.prototype,"toString",{get:()=>{ ++loads; return emit; }}); provider=function(){ throw new Test262Error(); }; assert.throws(Test262Error,()=>{Object(Symbol())/0;}); assert.sameValue(loads,1);"# = some false := by kernel_rfl

end JsProof.Test262.WrapperConversion.Controls

#print axioms JsProof.Test262.WrapperConversion.Controls.effects_mixed
#print axioms JsProof.Test262.WrapperConversion.Controls.effects_exhaust
#print axioms JsProof.Test262.WrapperConversion.Controls.effects_fail
#print axioms JsProof.Test262.WrapperConversion.Controls.effects_wrong
