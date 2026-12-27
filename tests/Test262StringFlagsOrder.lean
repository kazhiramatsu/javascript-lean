import Test262StringFlags
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.StringFlags.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem order_empty : checked r#"assert.throws(TypeError,function(){'x'. matchAll(/q/);});"# = some true := by kernel_rfl

theorem order_distinct : checked r#"assert.throws(TypeError,function(){'x'. matchAll(/B/siy);});"# = some true := by kernel_rfl

theorem order_no_global : checked r#"assert.throws(TypeError,function(){'x'. matchAll(/B/siy);});assert.throws(TypeError,function(){'x'. matchAll(/q/);});assert.throws(TypeError,function(){'x'. matchAll(/r/d);});"# = some true := by kernel_rfl

theorem order_redirection : checked r#"var p=/B/gi;Object.defineProperty(p,"flags",{value:"Gi"});assert.throws(TypeError,function(){'x'. matchAll(p);});"# = some true := by kernel_rfl

theorem order_receiver : checked r#"const p=/x/g;Object.defineProperty(p,"flags",{value:null});assert.throws(TypeError,function(){'x'. matchAll(p);});Object.defineProperty(RegExp.prototype,"flags",{get:function(){return undefined;}});assert.throws(TypeError,function(){'x'. matchAll(/z/ug);});"# = some true := by kernel_rfl

theorem order_old : checked r#"Object.defineProperty(RegExp.prototype,"flags",{get:function(){return undefined;}});assert.throws(TypeError,function(){'x'. matchAll(/z/ug);});assert.throws(TypeError,function(){'x'. matchAll(/5/g);});"# = some true := by kernel_rfl

theorem order_wrong : checked r#"assert.throws(Test262Error,function(){'x'. matchAll(/B/siy);});"# = some false := by kernel_rfl

theorem order_forced : checked r#"const p=/x/g;Object.defineProperty(p,"flags",{value:null});assert.throws(Test262Error,function(){'x'. matchAll(p);});"# = some false := by kernel_rfl

theorem order_shadow : checked r#"Object.defineProperty(RegExp.prototype,"flags",{get:function(){return undefined;}});assert.throws(TypeError,function(){'x'. matchAll(/z/ug);});assert.throws(Test262Error,function(){'x'. matchAll(/5/g);});"# = some false := by kernel_rfl

end JsProof.Test262.StringFlags.Controls

#print axioms JsProof.Test262.StringFlags.Controls.order_empty
#print axioms JsProof.Test262.StringFlags.Controls.order_distinct
#print axioms JsProof.Test262.StringFlags.Controls.order_no_global
#print axioms JsProof.Test262.StringFlags.Controls.order_redirection
#print axioms JsProof.Test262.StringFlags.Controls.order_receiver
#print axioms JsProof.Test262.StringFlags.Controls.order_old
#print axioms JsProof.Test262.StringFlags.Controls.order_wrong
#print axioms JsProof.Test262.StringFlags.Controls.order_forced
#print axioms JsProof.Test262.StringFlags.Controls.order_shadow
