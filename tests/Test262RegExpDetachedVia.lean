import Test262RegExpDetached
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpDetached.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem via_null : checked r#"["source","flags"].forEach(function(label) {
Object.defineProperty(this,label,{get:function(){throw new Test262Error(label+" invoked");},});
},this);
var showIt = RegExp.prototype.toString;
assert.throws(TypeError,function(){showIt.call(null);});"# = some true := by kernel_rfl

theorem via_false : checked r#"["flags"].forEach(function(label) {
Object.defineProperty(this,label,{get:function(){throw new Test262Error(label+" invoked");},});
},this);
var display = RegExp.prototype.toString;
assert.throws(TypeError,function(){display.call(false);});"# = some true := by kernel_rfl

theorem via_text : checked r#"["source"].forEach(function(label) {
Object.defineProperty(this,label,{get:function(){throw new Test262Error(label+" invoked");},});
},this);
var toString = RegExp.prototype.toString;
assert.throws(TypeError,function(){toString.call("abc");});"# = some true := by kernel_rfl

end JsProof.Test262.RegExpDetached.Controls

#print axioms JsProof.Test262.RegExpDetached.Controls.via_null
#print axioms JsProof.Test262.RegExpDetached.Controls.via_false
#print axioms JsProof.Test262.RegExpDetached.Controls.via_text
