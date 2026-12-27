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

theorem value_absent : checked r#"const dataset=[[false,Boolean.prototype]];
for(const [item,holder] of dataset){
holder.toString=function(){throw new Test262Error(`read ${typeof item}!`);}
let got=String.prototype.isWellFormed.call(item);delete holder.toString;
assert.sameValue(got,true,`checked ${typeof item}`);}
Symbol.prototype.toString=function(){throw new TypeError('bad');}
assert.throws(TypeError,()=>String.prototype.isWellFormed.call(Symbol()),`symbol input`);"# = some true := by kernel_rfl

theorem value_signed : checked r#"const dataset=[[-2,'-2',Number.prototype],[-3n,'-3',BigInt.prototype],];
for(const [item,text,holder] of dataset){
holder.toString=function(){throw new Test262Error(`read ${typeof item}!`);};
let got=String.prototype.toWellFormed.call(item);delete holder.toString;
assert.sameValue(got,text,`checked ${typeof item}`);}
Symbol.prototype.toString=function(){throw new TypeError('bad');};
assert.throws(TypeError,()=>String.prototype.toWellFormed.call(Symbol()),`symbol input`);"# = some true := by kernel_rfl

theorem value_repeat : checked r#"const dataset=[[4,'4',Number.prototype],[7,'7',Number.prototype]];
for(const [item,text,holder] of dataset){
holder.toString=function(){throw new Test262Error(`read ${typeof item}!`);};
let got=String.prototype.toWellFormed.call(item);delete holder.toString;
assert.sameValue(got,text,`checked ${typeof item}`);}
Symbol.prototype.toString=function(){throw new TypeError('bad');};
assert.throws(TypeError,()=>String.prototype.toWellFormed.call(Symbol()),`symbol input`);"# = some true := by kernel_rfl

theorem value_big : checked r#"const dataset=[[5n,BigInt.prototype]];
for(const [item,holder] of dataset){
holder.toString=function(){throw new Test262Error(`read ${typeof item}!`);};
let got=String.prototype.isWellFormed.call(item);delete holder.toString;
assert.sameValue(got,true,`checked ${typeof item}`);}
Symbol.prototype.toString=function(){throw new TypeError('bad');};
assert.throws(TypeError,()=>String.prototype.isWellFormed.call(Symbol()),`symbol input`);"# = some true := by kernel_rfl

end JsProof.Test262.StringPrimitiveGuard.Controls

#print axioms JsProof.Test262.StringPrimitiveGuard.Controls.value_absent
#print axioms JsProof.Test262.StringPrimitiveGuard.Controls.value_signed
#print axioms JsProof.Test262.StringPrimitiveGuard.Controls.value_repeat
#print axioms JsProof.Test262.StringPrimitiveGuard.Controls.value_big
