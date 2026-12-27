import Test262StringNonCallable
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringNonCallable.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem getter_symbol : checked r#"assert.sameValue(typeof String.prototype.matchAll,'function');function runCase(item){var r=/Q/ig;var times=0;Object.defineProperty(r,Symbol.matchAll,{get:function(){times++;return item;}});assert.throws(TypeError,function(){'input'.matchAll(r);});assert.sameValue(times,1);}runCase(Symbol());"# = some true := by kernel_rfl

theorem getter_repeat : checked r#"assert.sameValue(typeof String.prototype.matchAll,'function');function runCase(item){var r=/Q/ig;var times=0;Object.defineProperty(r,Symbol.matchAll,{get:function(){times++;return item;}});assert.throws(TypeError,function(){'input'.matchAll(r);});assert.sameValue(times,1);}runCase(Symbol());runCase(false);runCase(0);"# = some true := by kernel_rfl

theorem getter_big : checked r#"assert.sameValue(typeof String.prototype.matchAll,'function');function runCase(item){var r=/Q/ig;var times=0;Object.defineProperty(r,Symbol.matchAll,{get:function(){times++;return item;}});assert.throws(TypeError,function(){'input'.matchAll(r);});assert.sameValue(times,1);}runCase(12n);"# = some true := by kernel_rfl

theorem getter_text : checked r#"assert.sameValue(typeof String.prototype.matchAll,'function');function runCase(item){var r=/Q/ig;var times=0;Object.defineProperty(r,Symbol.matchAll,{get:function(){times++;return item;}});assert.throws(TypeError,function(){'input'.matchAll(r);});assert.sameValue(times,1);}runCase('');"# = some true := by kernel_rfl

theorem getter_replace : checked r#"assert.sameValue(typeof String.prototype.replaceAll,'function');function runCase(item){var r=/Q/ig;var times=0;Object.defineProperty(r,Symbol.replace,{get:function(){times++;return item;}});assert.throws(TypeError,function(){'input'.replaceAll(r);});assert.sameValue(times,1);}runCase(Symbol());"# = some true := by kernel_rfl

theorem getter_count : checked r#"assert.sameValue(typeof String.prototype.matchAll,'function');function runCase(item){var r=/Q/ig;var times=0;Object.defineProperty(r,Symbol.matchAll,{get:function(){times++;return item;}});assert.throws(TypeError,function(){'input'.matchAll(r);});assert.sameValue(times,2);}runCase(Symbol());"# = some false := by kernel_rfl

theorem getter_zero : checked r#"assert.sameValue(typeof String.prototype.matchAll,'function');function runCase(item){var r=/Q/ig;var times=0;Object.defineProperty(r,Symbol.matchAll,{get:function(){times++;return item;}});assert.throws(TypeError,function(){'input'.matchAll(r);});assert.sameValue(times,0);}runCase(Symbol());"# = some false := by kernel_rfl

theorem getter_type : checked r#"assert.sameValue(typeof String.prototype.matchAll,'symbol');function runCase(item){var r=/Q/ig;var times=0;Object.defineProperty(r,Symbol.matchAll,{get:function(){times++;return item;}});assert.throws(TypeError,function(){'input'.matchAll(r);});assert.sameValue(times,1);}runCase(Symbol());"# = some false := by kernel_rfl

end JsProof.Test262.StringNonCallable.Controls

#print axioms JsProof.Test262.StringNonCallable.Controls.getter_symbol
#print axioms JsProof.Test262.StringNonCallable.Controls.getter_repeat
#print axioms JsProof.Test262.StringNonCallable.Controls.getter_big
#print axioms JsProof.Test262.StringNonCallable.Controls.getter_text
#print axioms JsProof.Test262.StringNonCallable.Controls.getter_replace
#print axioms JsProof.Test262.StringNonCallable.Controls.getter_count
#print axioms JsProof.Test262.StringNonCallable.Controls.getter_zero
#print axioms JsProof.Test262.StringNonCallable.Controls.getter_type
