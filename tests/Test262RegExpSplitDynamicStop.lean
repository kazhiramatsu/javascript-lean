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

theorem stop_zero : checked r#"var rx={constructor:function(){}};var calls=0;var pieces;rx.constructor[Symbol.species]=function(){return {exec:function(){calls+=1;throw new Test262Error('halt');}};};pieces=RegExp.prototype[Symbol.split].call(rx,'xyz',0);assert(Array.isArray(pieces));assert.sameValue(pieces.length,0);assert.sameValue(calls,0);"# = some true := by kernel_rfl

theorem stop_setter : checked r#"var rx={constructor:function(){}};var calls=0;rx.constructor[Symbol.species]=function(){return {set lastIndex(_){throw new Test262Error('halt');},exec:function(){calls+=1;}};};assert.throws(Test262Error,function(){RegExp.prototype[Symbol.split].call(rx,'xyz');});assert.sameValue(calls,0);"# = some true := by kernel_rfl

theorem stop_getter : checked r#"var rx={constructor:function(){}};var calls=0;var splitter={set lastIndex(_) {},get lastIndex(){throw new Test262Error('halt');},exec:function(){calls+=1;return [];}};rx.constructor[Symbol.species]=function(){return splitter;};assert.throws(Test262Error,function(){RegExp.prototype[Symbol.split].call(rx,'xyz');});assert.sameValue(calls,1);"# = some true := by kernel_rfl

theorem stop_exec : checked r#"var rx={constructor:function(){}};var calls=0;rx.constructor[Symbol.species]=function(){return {exec:function(){calls+=1;throw new Test262Error('halt');}};};assert.throws(Test262Error,function(){RegExp.prototype[Symbol.split].call(rx,'');});assert.sameValue(calls,1);"# = some true := by kernel_rfl

theorem stop_empty_miss : checked r#"var rx={constructor:function(){}};var calls=0;var pieces;var splitter={set lastIndex(v){throw new Test262Error('halt');},exec:function(){calls+=1;return null;}};rx.constructor[Symbol.species]=function(){return splitter;};pieces=RegExp.prototype[Symbol.split].call(rx,'');assert(Array.isArray(pieces));assert.sameValue(pieces.length,1);assert.sameValue(pieces[0],'');assert.sameValue(calls,1);"# = some true := by kernel_rfl

theorem stop_empty_hit : checked r#"var rx={constructor:function(){}};var calls=0;var pieces;var splitter={set lastIndex(v){throw new Test262Error('halt');},exec:function(){calls+=1;return ['ok'];}};rx.constructor[Symbol.species]=function(){return splitter;};pieces=RegExp.prototype[Symbol.split].call(rx,'');assert(Array.isArray(pieces));assert.sameValue(pieces.length,0);assert.sameValue(calls,1);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpSplitDynamic.Controls

#print axioms JsProof.Test262.RegExpSplitDynamic.Controls.stop_zero
#print axioms JsProof.Test262.RegExpSplitDynamic.Controls.stop_setter
#print axioms JsProof.Test262.RegExpSplitDynamic.Controls.stop_getter
#print axioms JsProof.Test262.RegExpSplitDynamic.Controls.stop_exec
#print axioms JsProof.Test262.RegExpSplitDynamic.Controls.stop_empty_miss
#print axioms JsProof.Test262.RegExpSplitDynamic.Controls.stop_empty_hit
