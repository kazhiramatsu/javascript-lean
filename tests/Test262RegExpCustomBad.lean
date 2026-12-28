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

theorem bad_index : checked r#"var f={exec:function(){return {index:'answer'};}};assert.sameValue(RegExp.prototype[Symbol.search].call(f,'s'),'wrong');"# = some false := by kernel_rfl

theorem bad_class : checked r#"var p={get index(){throw new Test262Error();}};var f={exec(){return p;}};assert.throws(TypeError,function(){RegExp.prototype[Symbol.search].call(f,'s');});"# = some false := by kernel_rfl

theorem bad_restore : checked r#"var f={lastIndex:9,exec:function(){throw new Test262Error();}};assert.throws(Test262Error,function(){RegExp.prototype[Symbol.search].call(f,'s');});assert.sameValue(f.lastIndex,9);"# = some false := by kernel_rfl

theorem bad_sign : checked r#"var m=/x/;var seen;m.lastIndex=-0;m.exec=function(){seen=m.lastIndex;return null;};assert.sameValue(m[Symbol.search](''),-1);assert.sameValue(seen,-0);assert.sameValue(m.lastIndex,-0);"# = some false := by kernel_rfl

theorem bad_after : checked r#"var m=/x/;m.exec=function(){m.lastIndex=-0;return null;};assert.sameValue(m[Symbol.search](''),-1);assert.sameValue(m.lastIndex,-0);"# = some false := by kernel_rfl

theorem bad_calls : checked r#"var calls=0;var f={get lastIndex(){return this.lastIndex_;},set lastIndex(_){if(calls===1){throw new Test262Error();}this.lastIndex_=_;},exec:function(){calls+=1;return null;}};assert.throws(Test262Error,function(){RegExp.prototype[Symbol.search].call(f,'s');});assert.sameValue(calls,0);"# = some false := by kernel_rfl

theorem bad_early : checked r#"var calls=0;var f={get lastIndex(){calls++;},exec(){calls++;return null;}};assert.throws(TypeError,function(){RegExp.prototype[Symbol.search].call(f,'s');});assert.sameValue(calls,2);"# = some false := by kernel_rfl

theorem bad_writes : checked r#"var old;var after;var reads;var writes;var n;var ans;var f={get lastIndex(){reads++;return old;},set lastIndex(v){writes++;old=v;},exec(){n++;old=after;return null;}};function seed(a,b){old=a;after=b;reads=0;writes=0;n=0;}seed(7,4);ans=RegExp.prototype[Symbol.search].call(f,'s');assert.sameValue(ans,-1);assert.sameValue(old,7);assert.sameValue(reads,2);assert.sameValue(writes,1);assert.sameValue(n,1);"# = some false := by kernel_rfl

end JsProof.Test262.RegExpCustom.Controls

#print axioms JsProof.Test262.RegExpCustom.Controls.bad_index
#print axioms JsProof.Test262.RegExpCustom.Controls.bad_class
#print axioms JsProof.Test262.RegExpCustom.Controls.bad_restore
#print axioms JsProof.Test262.RegExpCustom.Controls.bad_sign
#print axioms JsProof.Test262.RegExpCustom.Controls.bad_after
#print axioms JsProof.Test262.RegExpCustom.Controls.bad_calls
#print axioms JsProof.Test262.RegExpCustom.Controls.bad_early
#print axioms JsProof.Test262.RegExpCustom.Controls.bad_writes
