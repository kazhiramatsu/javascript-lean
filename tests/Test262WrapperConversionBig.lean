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

theorem big_multiply : checked r#"const Original=BigInt.prototype.valueOf; let reads=0; let calls=0; let provider=function(){ ++calls; return Original.call(this) * 2n; }; Object.defineProperty(BigInt.prototype,"valueOf",{get:()=>{ ++reads; return provider; }}); assert.sameValue(Object(-3n)*2n,-12n);"# = some true := by kernel_rfl

theorem big_add : checked r#"const Original=BigInt.prototype.valueOf; let reads=0; let calls=0; let provider=function(){ ++calls; return Original.call(this) * 2n; }; Object.defineProperty(BigInt.prototype,"valueOf",{get:()=>{ ++reads; return provider; }}); assert.sameValue(Object(-3n)+1n,-5n); assert.sameValue(reads,1);"# = some true := by kernel_rfl

theorem big_numeric : checked r#"const Original=BigInt.prototype.valueOf; let reads=0; let calls=0; let provider=function(){ ++calls; return Original.call(this) * 2n; }; Object.defineProperty(BigInt.prototype,"valueOf",{get:()=>{ ++reads; return provider; }}); assert.throws(TypeError,()=>{1+Object(2n);}); assert.sameValue(calls,1);"# = some true := by kernel_rfl

theorem big_label : checked r#"const Label=BigInt.prototype.toString; let loads=0; let passes=0; let emit=function(){ ++passes; return `${Label.call(this)}Q`; }; Object.defineProperty(BigInt.prototype,"toString",{get:()=>{ ++loads; return emit; }}); assert.sameValue(`${Object(5n)}`,"5Q"); assert.sameValue(passes,1);"# = some true := by kernel_rfl

theorem big_default : checked r#"const Label=BigInt.prototype.toString; let loads=0; let passes=0; let emit=function(){ ++passes; return `${Label.call(this)}Q`; }; Object.defineProperty(BigInt.prototype,"toString",{get:()=>{ ++loads; return emit; }}); assert.sameValue(""+Object(5n),"5"); assert.sameValue(loads,0);"# = some true := by kernel_rfl

theorem big_key : checked r#"const Label=BigInt.prototype.toString; let loads=0; let passes=0; let emit=function(){ ++passes; return `${Label.call(this)}Q`; }; Object.defineProperty(BigInt.prototype,"toString",{get:()=>{ ++loads; return emit; }}); assert.sameValue({"5":1,"5Q":2}[Object(5n)],2);"# = some true := by kernel_rfl

theorem big_wrong : checked r#"const Original=BigInt.prototype.valueOf; let reads=0; let calls=0; let provider=function(){ ++calls; return Original.call(this) * 2n; }; Object.defineProperty(BigInt.prototype,"valueOf",{get:()=>{ ++reads; return provider; }}); assert.sameValue(Object(2n)+1n,3n);"# = some false := by kernel_rfl

theorem big_wrong_loads : checked r#"const Label=BigInt.prototype.toString; let loads=0; let passes=0; let emit=function(){ ++passes; return `${Label.call(this)}Q`; }; Object.defineProperty(BigInt.prototype,"toString",{get:()=>{ ++loads; return emit; }}); assert.sameValue(""+Object(5n),"5"); assert.sameValue(loads,1);"# = some false := by kernel_rfl

theorem big_wrong_template : checked r#"const Label=BigInt.prototype.toString; let loads=0; let passes=0; let emit=function(){ ++passes; return `${Label.call(this)}Q`; }; Object.defineProperty(BigInt.prototype,"toString",{get:()=>{ ++loads; return emit; }}); assert.sameValue(`${Object(5n)}`,"5");"# = some false := by kernel_rfl

end JsProof.Test262.WrapperConversion.Controls

#print axioms JsProof.Test262.WrapperConversion.Controls.big_multiply
#print axioms JsProof.Test262.WrapperConversion.Controls.big_add
#print axioms JsProof.Test262.WrapperConversion.Controls.big_numeric
#print axioms JsProof.Test262.WrapperConversion.Controls.big_label
#print axioms JsProof.Test262.WrapperConversion.Controls.big_default
#print axioms JsProof.Test262.WrapperConversion.Controls.big_key
#print axioms JsProof.Test262.WrapperConversion.Controls.big_wrong
#print axioms JsProof.Test262.WrapperConversion.Controls.big_wrong_loads
#print axioms JsProof.Test262.WrapperConversion.Controls.big_wrong_template
