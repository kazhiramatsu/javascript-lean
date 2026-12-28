import Test262RegExpSplitDynamic
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpSplitDynamic.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem seen_first : checked r#"var rx={constructor:function(){}};var data={length:4,1:'ok',get 2(){throw new Test262Error('halt');}};var pieces;var splitter={exec:function(){this.lastIndex=1;return data;}};rx.constructor[Symbol.species]=function(){return splitter;};pieces=RegExp.prototype[Symbol.split].call(rx,'xyz',2);assert(Array.isArray(pieces));assert.sameValue(pieces.length,2);assert.sameValue(pieces[0],'');assert.sameValue(pieces[1],'ok');"# = some true := by kernel_rfl

theorem seen_length : checked r#"var rx={constructor:function(){}};var pieces;var splitter={exec:function(){this.lastIndex=1;return {get length(){throw new Test262Error('halt');}};}};rx.constructor[Symbol.species]=function(){return splitter;};pieces=RegExp.prototype[Symbol.split].call(rx,'xyz',1);assert(Array.isArray(pieces));assert.sameValue(pieces.length,1);assert.sameValue(pieces[0],'');"# = some true := by kernel_rfl

theorem seen_capture : checked r#"var rx={constructor:function(){}};var data={length:4,1:'ok',get 2(){throw new Test262Error('halt');}};var splitter={exec:function(){this.lastIndex=1;return data;}};rx.constructor[Symbol.species]=function(){return splitter;};assert.throws(Test262Error,function(){RegExp.prototype[Symbol.split].call(rx,'xyz');});"# = some true := by kernel_rfl

theorem seen_write : checked r#"var rx={constructor:function(){}};var log='';var splitter={set lastIndex(v){log+=v+';';},exec:function(){return null;}};rx.constructor[Symbol.species]=function(){return splitter;};RegExp.prototype[Symbol.split].call(rx,'xyz');assert.sameValue(log,'0;1;2;');"# = some true := by kernel_rfl

theorem seen_both : checked r#"var rx={constructor:function(){}};var log='';var k=0;var splitter={set lastIndex(v){k=v;log+=v+';';},get lastIndex(){return k;},exec:function(){k+=1;return ['z'];}};rx.constructor[Symbol.species]=function(){return splitter;};RegExp.prototype[Symbol.split].call(rx,'xyz');assert.sameValue(log,'0;1;2;');"# = some true := by kernel_rfl

end JsProof.Test262.RegExpSplitDynamic.Controls

#print axioms JsProof.Test262.RegExpSplitDynamic.Controls.seen_first
#print axioms JsProof.Test262.RegExpSplitDynamic.Controls.seen_length
#print axioms JsProof.Test262.RegExpSplitDynamic.Controls.seen_capture
#print axioms JsProof.Test262.RegExpSplitDynamic.Controls.seen_write
#print axioms JsProof.Test262.RegExpSplitDynamic.Controls.seen_both
