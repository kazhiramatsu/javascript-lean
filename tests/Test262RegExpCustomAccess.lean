import Test262RegExpCustom
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpCustom.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem access_raised : checked r#"var calls=0;var f={get lastIndex(){return this.lastIndex_;},set lastIndex(_){if(calls===1){throw new Test262Error();}this.lastIndex_=_;},exec:function(){calls+=1;return null;}};assert.throws(Test262Error,function(){RegExp.prototype[Symbol.search].call(f,'s');});assert.sameValue(calls,1);"# = some true := by kernel_rfl

theorem access_disable : checked r#"var calls=0;var f={exec:function(){Object.defineProperty(f,'lastIndex',{writable:false});calls++;return null;}};assert.throws(TypeError,function(){RegExp.prototype[Symbol.search].call(f,'s');});assert.sameValue(calls,1);"# = some true := by kernel_rfl

theorem access_getonly : checked r#"var calls=0;var f={get lastIndex(){calls++;},exec(){calls++;return null;}};assert.throws(TypeError,function(){RegExp.prototype[Symbol.search].call(f,'s');});assert.sameValue(calls,1);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpCustom.Controls

#print axioms JsProof.Test262.RegExpCustom.Controls.access_raised
#print axioms JsProof.Test262.RegExpCustom.Controls.access_disable
#print axioms JsProof.Test262.RegExpCustom.Controls.access_getonly
