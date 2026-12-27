import Test262StringPoison
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringPoison.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem flags_native : checked r#"assert.sameValue(typeof String.prototype.replaceAll,"function","available");var hits=0;var danger={toString(){hits+=1;throw "invoked";},};var r=/z/;assert.throws(TypeError,function(){'k'.replaceAll.call(danger,r,danger);});assert.sameValue(hits,0);"# = some true := by kernel_rfl

theorem flags_shadow : checked r#"var hits=0;var danger={toString(){hits+=1;throw "invoked";},};var r=/A/mi;assert.throws(TypeError,function(){'k'.replaceAll.call(danger,r,danger);});Object.defineProperty(r,"flags",{value:"GXG",writable:true,configurable:true,});assert.throws(TypeError,function(){'k'.replaceAll.call(danger,r,danger);});assert.sameValue(hits,0);"# = some true := by kernel_rfl

theorem flags_cell : checked r#"var hits=0;var danger={toString(){hits+=1;throw "invoked";},};var reads=0;var tag=undefined;var r={[Symbol.match]:true,get flags(){reads+=1;return tag;}};assert.throws(TypeError,function(){'k'.replaceAll.call(danger,r,danger);});assert.sameValue(reads,1);reads=0;tag=null;assert.throws(TypeError,function(){'k'.replaceAll.call(danger,r,danger);});assert.sameValue(reads,1);assert.sameValue(hits,0);"# = some true := by kernel_rfl

theorem flags_symbol : checked r#"var hits=0;var danger={toString(){hits+=1;throw "invoked";},};var r={[Symbol.match]:true,flags:Symbol(),toString(){throw "invalid";}};assert.throws(TypeError,function(){'k'.replaceAll.call(danger,r,danger);});r.flags={toString(){throw new Test262Error();}};assert.throws(Test262Error,function(){'k'.replaceAll.call(danger,r,danger);});assert.sameValue(hits,0);"# = some true := by kernel_rfl

theorem flags_count : checked r#"var hits=0;var danger={toString(){hits+=1;throw "invoked";},};var reads=0;var r=/t/;Object.defineProperty(r,Symbol.match,{get(){reads+=1;return 4;}});Object.defineProperty(r,"flags",{get(){throw new Test262Error;}});assert.throws(Test262Error,function(){'k'.replaceAll.call(danger,r,danger);});assert.sameValue(reads,1);assert.sameValue(hits,0);"# = some true := by kernel_rfl

theorem flags_wrong_read : checked r#"var hits=0;var danger={toString(){hits+=1;throw "invoked";},};var reads=0;var r=/t/;Object.defineProperty(r,Symbol.match,{get(){reads+=1;return 4;}});Object.defineProperty(r,"flags",{get(){throw new Test262Error;}});assert.throws(Test262Error,function(){'k'.replaceAll.call(danger,r,danger);});assert.sameValue(reads,0);assert.sameValue(hits,0);"# = some false := by kernel_rfl

theorem flags_wrong_symbol : checked r#"var hits=0;var danger={toString(){hits+=1;throw "invoked";},};var r={[Symbol.match]:true,flags:Symbol(),toString(){throw "invalid";}};assert.throws(Test262Error,function(){'k'.replaceAll.call(danger,r,danger);});r.flags={toString(){throw new Test262Error();}};assert.throws(Test262Error,function(){'k'.replaceAll.call(danger,r,danger);});assert.sameValue(hits,0);"# = some false := by kernel_rfl

theorem flags_wrong_class : checked r#"var hits=0;var danger={toString(){hits+=1;throw "invoked";},};var r=/A/mi;assert.throws(Test262Error,function(){'k'.replaceAll.call(danger,r,danger);});Object.defineProperty(r,"flags",{value:"GXG",writable:true,configurable:true,});assert.throws(TypeError,function(){'k'.replaceAll.call(danger,r,danger);});assert.sameValue(hits,0);"# = some false := by kernel_rfl

theorem flags_reset : checked r#"var hits=0;var danger={toString(){hits+=1;throw "invoked";},};var reads=0;var tag=undefined;var r={[Symbol.match]:true,get flags(){reads+=1;return tag;}};assert.throws(TypeError,function(){'k'.replaceAll.call(danger,r,danger);});assert.sameValue(reads,1);tag=null;assert.throws(TypeError,function(){'k'.replaceAll.call(danger,r,danger);});assert.sameValue(reads,1);assert.sameValue(hits,0);"# = some false := by kernel_rfl

end JsProof.Test262.StringPoison.Controls

#print axioms JsProof.Test262.StringPoison.Controls.flags_native
#print axioms JsProof.Test262.StringPoison.Controls.flags_shadow
#print axioms JsProof.Test262.StringPoison.Controls.flags_cell
#print axioms JsProof.Test262.StringPoison.Controls.flags_symbol
#print axioms JsProof.Test262.StringPoison.Controls.flags_count
#print axioms JsProof.Test262.StringPoison.Controls.flags_wrong_read
#print axioms JsProof.Test262.StringPoison.Controls.flags_wrong_symbol
#print axioms JsProof.Test262.StringPoison.Controls.flags_wrong_class
#print axioms JsProof.Test262.StringPoison.Controls.flags_reset
