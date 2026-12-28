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

theorem number_last : checked r#"var rx={constructor:function(){}};var next;var splitter={set lastIndex(_) {},get lastIndex(){return next;},exec:function(){return [];}};rx.constructor[Symbol.species]=function(){return splitter;};next=Symbol.search;assert.throws(TypeError,function(){RegExp.prototype[Symbol.split].call(rx,'xyz');});next={valueOf:function(){throw new Test262Error('halt');}};assert.throws(Test262Error,function(){RegExp.prototype[Symbol.split].call(rx,'xyz');});"# = some true := by kernel_rfl

theorem number_size : checked r#"var rx={constructor:function(){}};var next;var splitter={exec:function(){return {length:next};}};rx.constructor[Symbol.species]=function(){return splitter;};next=Symbol.search;assert.throws(TypeError,function(){RegExp.prototype[Symbol.split].call(rx,'xyz');});next={valueOf:function(){throw new Test262Error('halt');}};assert.throws(Test262Error,function(){RegExp.prototype[Symbol.split].call(rx,'xyz');});"# = some true := by kernel_rfl

theorem number_truncate : checked r#"var rx={constructor:function(){}};var pieces;var splitter={set lastIndex(_) {},get lastIndex(){return {valueOf:function(){return 1.7;}};},exec:function(){return [];}};rx.constructor[Symbol.species]=function(){return splitter;};pieces=RegExp.prototype[Symbol.split].call(rx,'xyz');assert(Array.isArray(pieces));assert.sameValue(pieces.length,2);assert.sameValue(pieces[0],'');assert.sameValue(pieces[1],'yz');"# = some true := by kernel_rfl

theorem number_captures : checked r#"var rx={constructor:function(){}};var pieces;var splitter={exec:function(){splitter.lastIndex=1;return {length:{valueOf:function(){return 2.8;}},0:'q',1:'b',2:'z'};}};rx.constructor[Symbol.species]=function(){return splitter;};pieces=RegExp.prototype[Symbol.split].call(rx,'p');assert(Array.isArray(pieces));assert.sameValue(pieces.length,3);assert.sameValue(pieces[0],'');assert.sameValue(pieces[1],'b');assert.sameValue(pieces[2],'');"# = some true := by kernel_rfl

end JsProof.Test262.RegExpSplitDynamic.Controls

#print axioms JsProof.Test262.RegExpSplitDynamic.Controls.number_last
#print axioms JsProof.Test262.RegExpSplitDynamic.Controls.number_size
#print axioms JsProof.Test262.RegExpSplitDynamic.Controls.number_truncate
#print axioms JsProof.Test262.RegExpSplitDynamic.Controls.number_captures
