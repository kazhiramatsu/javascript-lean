import Test262StringPrimitiveGuard
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringPrimitiveGuard.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem errors_flag : checked r#"const dataset=[[9,Number.prototype]];
for(const [item,holder] of dataset){
holder.toString=function(){throw new Test262Error(`read ${typeof item}!`);};
let got=String.prototype.isWellFormed.call(item);delete holder.toString;
assert.sameValue(got,false,`checked ${typeof item}`);}
Symbol.prototype.toString=function(){throw new TypeError('bad');};
assert.throws(TypeError,()=>String.prototype.isWellFormed.call(Symbol()),`symbol input`);"# = some false := by kernel_rfl

theorem errors_text : checked r#"const dataset=[[true,'false',Boolean.prototype]];
for(const [item,text,holder] of dataset){
holder.toString=function(){throw new Test262Error(`read ${typeof item}!`);};
let got=String.prototype.toWellFormed.call(item);delete holder.toString;
assert.sameValue(got,text,`checked ${typeof item}`);}
Symbol.prototype.toString=function(){throw new TypeError('bad');};
assert.throws(TypeError,()=>String.prototype.toWellFormed.call(Symbol()),`symbol input`);"# = some false := by kernel_rfl

end JsProof.Test262.StringPrimitiveGuard.Controls

#print axioms JsProof.Test262.StringPrimitiveGuard.Controls.errors_flag
#print axioms JsProof.Test262.StringPrimitiveGuard.Controls.errors_text
