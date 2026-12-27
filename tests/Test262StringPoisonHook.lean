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

theorem hook_first : checked r#"var hits=0;var danger={toString(){hits+=1;throw "invoked";},};var r={get [Symbol.match](){throw new Test262Error();},get flags(){throw new Test262Error();}};assert.throws(Test262Error,function(){'k'.replaceAll.call(danger,r,danger);});assert.sameValue(hits,0);"# = some true := by kernel_rfl

theorem hook_replace : checked r#"var hits=0;var danger={toString(){hits+=1;throw "invoked";},};var r={[Symbol.match]:false,flags:Symbol(),[Symbol.replace](){throw new Test262Error();},toString(){throw "invalid";}};assert.throws(Test262Error,function(){'k'.replaceAll.call(danger,r,danger);});assert.sameValue(hits,0);"# = some true := by kernel_rfl

theorem hook_get : checked r#"var hits=0;var danger={toString(){hits+=1;throw "invoked";},};var r={[Symbol.match]:false,flags:Symbol(),get [Symbol.replace](){throw new Test262Error();},toString(){throw "invalid";}};assert.throws(Test262Error,function(){'k'.replaceAll.call(danger,r,danger);});r={[Symbol.match]:false,flags:Symbol(),[Symbol.replace]:{},toString(){throw "invalid";}};assert.throws(TypeError,function(){'k'.replaceAll.call(danger,r,danger);});assert.sameValue(hits,0);"# = some true := by kernel_rfl

theorem hook_empty : checked r#"var hits=0;var danger={toString(){hits+=1;throw "invoked";},};var r={[Symbol.match]:false,flags:Symbol(),[Symbol.replace]:"",toString(){throw "invalid";}};assert.throws(TypeError,function(){'k'.replaceAll.call(danger,r,danger);});assert.sameValue(hits,0);"# = some true := by kernel_rfl

theorem hook_symbol : checked r#"var hits=0;var danger={toString(){hits+=1;throw "invoked";},};var r={[Symbol.match]:false,flags:Symbol(),[Symbol.replace]:Symbol(),toString(){throw "invalid";}};assert.throws(TypeError,function(){'k'.replaceAll.call(danger,r,danger);});assert.sameValue(hits,0);"# = some true := by kernel_rfl

theorem hook_order : checked r#"var hits=0;var danger={toString(){hits+=1;throw "invoked";},};var r={[Symbol.match]:true,flags:Symbol(),[Symbol.replace](){throw new Test262Error();},toString(){throw "invalid";}};assert.throws(Test262Error,function(){'k'.replaceAll.call(danger,r,danger);});assert.sameValue(hits,0);"# = some false := by kernel_rfl

theorem hook_counter : checked r#"var hits=0;var danger={toString(){hits+=1;throw "invoked";},};var r={[Symbol.match]:false,flags:Symbol(),get [Symbol.replace](){throw new Test262Error();},toString(){throw "invalid";}};assert.throws(Test262Error,function(){'k'.replaceAll.call(danger,r,danger);});r={[Symbol.match]:false,flags:Symbol(),[Symbol.replace]:{},toString(){throw "invalid";}};assert.throws(TypeError,function(){'k'.replaceAll.call(danger,r,danger);});assert.sameValue(hits,1);"# = some false := by kernel_rfl

theorem hook_wrong : checked r#"var hits=0;var danger={toString(){hits+=1;throw "invoked";},};var r={[Symbol.match]:false,flags:Symbol(),[Symbol.replace]:"",toString(){throw "invalid";}};assert.throws(Test262Error,function(){'k'.replaceAll.call(danger,r,danger);});assert.sameValue(hits,0);"# = some false := by kernel_rfl

end JsProof.Test262.StringPoison.Controls

#print axioms JsProof.Test262.StringPoison.Controls.hook_first
#print axioms JsProof.Test262.StringPoison.Controls.hook_replace
#print axioms JsProof.Test262.StringPoison.Controls.hook_get
#print axioms JsProof.Test262.StringPoison.Controls.hook_empty
#print axioms JsProof.Test262.StringPoison.Controls.hook_symbol
#print axioms JsProof.Test262.StringPoison.Controls.hook_order
#print axioms JsProof.Test262.StringPoison.Controls.hook_counter
#print axioms JsProof.Test262.StringPoison.Controls.hook_wrong
