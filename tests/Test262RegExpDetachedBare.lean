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

theorem bare_shadow : checked r#"["flags","source"].forEach(function(label) {
Object.defineProperty(this,label,{get:function(){throw new Test262Error(label+" invoked");},});
},this);
var toString = RegExp.prototype.toString;
assert.throws(TypeError,function(){toString();});"# = some true := by kernel_rfl

theorem bare_fresh : checked r#"["source"].forEach(function(label) {
Object.defineProperty(this,label,{get:function(){throw new Test262Error(label+" invoked");},});
},this);
var extract = RegExp.prototype.toString;
assert.throws(TypeError,function(){extract();});"# = some true := by kernel_rfl

theorem bare_flags : checked r#"["flags"].forEach(function(label) {
Object.defineProperty(this,label,{get:function(){throw new Test262Error(label+" invoked");},});
},this);
var printIt = RegExp.prototype.toString;
assert.throws(TypeError,function(){printIt();});"# = some true := by kernel_rfl

theorem bare_empty_call : checked r#"["source","flags"].forEach(function(label) {
Object.defineProperty(this,label,{get:function(){throw new Test262Error(label+" invoked");},});
},this);
var toString = RegExp.prototype.toString;
assert.throws(TypeError,function(){toString.call();});"# = some true := by kernel_rfl

end JsProof.Test262.RegExpDetached.Controls

#print axioms JsProof.Test262.RegExpDetached.Controls.bare_shadow
#print axioms JsProof.Test262.RegExpDetached.Controls.bare_fresh
#print axioms JsProof.Test262.RegExpDetached.Controls.bare_flags
#print axioms JsProof.Test262.RegExpDetached.Controls.bare_empty_call
