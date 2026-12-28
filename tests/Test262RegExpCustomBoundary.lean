import Test262RegExpCustom
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCustom.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_compound : accepted "var calls=0;var f={get lastIndex(){return this.lastIndex_;},set lastIndex(_){if(calls===1){throw new Test262Error();}this.lastIndex_=_;},exec:function(){calls+ =1;return null;}};assert.throws(Test262Error,function(){RegExp.prototype[Symbol.search].call(f,'s');});assert.sameValue(calls,1);" = false := by kernel_rfl

theorem excluded_loose : accepted "var calls=0;var f={get lastIndex(){return this.lastIndex_;},set lastIndex(_){if(calls==1){throw new Test262Error();}this.lastIndex_=_;},exec:function(){calls+=1;return null;}};assert.throws(Test262Error,function(){RegExp.prototype[Symbol.search].call(f,'s');});assert.sameValue(calls,1);" = false := by kernel_rfl

theorem excluded_newline : accepted "var calls=0;var f={get lastIndex(){return this.lastIndex_;},set lastIndex(_){if(calls===1){throw\nnew Test262Error();}this.lastIndex_=_;},exec:function(){calls+=1;return null;}};assert.throws(Test262Error,function(){RegExp.prototype[Symbol.search].call(f,'s');});assert.sameValue(calls,1);" = false := by kernel_rfl

theorem excluded_postfix : accepted "var calls=0;var f={exec:function(){Object.defineProperty(f,'lastIndex',{writable:false});calls\n++;return null;}};assert.throws(TypeError,function(){RegExp.prototype[Symbol.search].call(f,'s');});assert.sameValue(calls,1);" = false := by kernel_rfl

theorem excluded_receiver : accepted "var f={exec:function(){return {index:'answer'};}};assert.sameValue(RegExp.prototype[Symbol.match].call(f,'s'),'answer');" = false := by kernel_rfl

theorem excluded_shadow : accepted "var arguments;var f={exec:function(){return v;}};v=Symbol();assert.throws(TypeError,function(){RegExp.prototype[Symbol.search].call(f,'s');});v=-3;assert.throws(TypeError,function(){RegExp.prototype[Symbol.search].call(f,'s');});" = false := by kernel_rfl

theorem excluded_param : accepted "var old;var after;var reads;var writes;var n;var ans;var f={get lastIndex(){reads++;return old;},set lastIndex(v){writes++;old=v;},exec(){n++;old=after;return null;}};function seed(a,a){old=a;after=b;reads=0;writes=0;n=0;}seed(7,4);ans=RegExp.prototype[Symbol.search].call(f,'s');assert.sameValue(ans,-1);assert.sameValue(old,7);assert.sameValue(reads,2);assert.sameValue(writes,2);assert.sameValue(n,1);" = false := by kernel_rfl

theorem excluded_returns : accepted "var f={exec:function(){return\n{index:'answer'};}};assert.sameValue(RegExp.prototype[Symbol.search].call(f,'s'),'answer');" = false := by kernel_rfl

theorem excluded_extra : accepted "var f={exec:function(){return {index:'answer'};}};assert.sameValue(RegExp.prototype[Symbol.search].call(f,'s'),'answer');other();" = false := by kernel_rfl

theorem excluded_eval : accepted "var f={lastIndex:eval('9'),exec:function(){throw new Test262Error();}};assert.throws(Test262Error,function(){RegExp.prototype[Symbol.search].call(f,'s');});assert.sameValue(f.lastIndex,0);" = false := by kernel_rfl

theorem excluded_key : accepted "var calls=0;var f={exec:function(){Object.defineProperty(f,'index',{writable:false});calls++;return null;}};assert.throws(TypeError,function(){RegExp.prototype[Symbol.search].call(f,'s');});assert.sameValue(calls,1);" = false := by kernel_rfl

end JsProof.Test262.RegExpCustom.Boundary

#print axioms JsProof.Test262.RegExpCustom.Boundary.excluded_compound
#print axioms JsProof.Test262.RegExpCustom.Boundary.excluded_loose
#print axioms JsProof.Test262.RegExpCustom.Boundary.excluded_newline
#print axioms JsProof.Test262.RegExpCustom.Boundary.excluded_postfix
#print axioms JsProof.Test262.RegExpCustom.Boundary.excluded_receiver
#print axioms JsProof.Test262.RegExpCustom.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpCustom.Boundary.excluded_param
#print axioms JsProof.Test262.RegExpCustom.Boundary.excluded_returns
#print axioms JsProof.Test262.RegExpCustom.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpCustom.Boundary.excluded_eval
#print axioms JsProof.Test262.RegExpCustom.Boundary.excluded_key
