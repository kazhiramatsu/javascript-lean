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

theorem bad_order : checked r#"var rx={constructor:function(){}};var calls=0;rx.constructor[Symbol.species]=function(){return {set lastIndex(_){throw new Test262Error('halt');},exec:function(){calls+=1;}};};assert.throws(Test262Error,function(){RegExp.prototype[Symbol.split].call(rx,'xyz');});assert.sameValue(calls,1);"# = some false := by kernel_rfl

theorem bad_missing : checked r#"var rx={constructor:function(){}};var calls=0;var splitter={set lastIndex(_) {},get lastIndex(){throw new Test262Error('halt');},exec:function(){calls+=1;return [];}};rx.constructor[Symbol.species]=function(){return splitter;};assert.throws(Test262Error,function(){RegExp.prototype[Symbol.split].call(rx,'xyz');});assert.sameValue(calls,0);"# = some false := by kernel_rfl

theorem bad_limit : checked r#"var rx={constructor:function(){}};var data={length:4,1:'ok',get 2(){throw new Test262Error('halt');}};var pieces;var splitter={exec:function(){this.lastIndex=1;return data;}};rx.constructor[Symbol.species]=function(){return splitter;};pieces=RegExp.prototype[Symbol.split].call(rx,'xyz',3);assert(Array.isArray(pieces));assert.sameValue(pieces.length,2);assert.sameValue(pieces[0],'');assert.sameValue(pieces[1],'ok');"# = some false := by kernel_rfl

theorem bad_size : checked r#"var rx={constructor:function(){}};var pieces;var splitter={exec:function(){splitter.lastIndex=1;return {length:{valueOf:function(){return 3.8;}},0:'q',1:'b',2:'z'};}};rx.constructor[Symbol.species]=function(){return splitter;};pieces=RegExp.prototype[Symbol.split].call(rx,'p');assert(Array.isArray(pieces));assert.sameValue(pieces.length,3);assert.sameValue(pieces[0],'');assert.sameValue(pieces[1],'b');assert.sameValue(pieces[2],'');"# = some false := by kernel_rfl

theorem bad_indices : checked r#"var rx={constructor:function(){}};var log='';var splitter={set lastIndex(v){log+=v+';';},exec:function(){return null;}};rx.constructor[Symbol.species]=function(){return splitter;};RegExp.prototype[Symbol.split].call(rx,'xyz');assert.sameValue(log,'1;2;3;');"# = some false := by kernel_rfl

theorem bad_throw : checked r#"var rx={constructor:function(){}};var next;var splitter={set lastIndex(_) {},get lastIndex(){return next;},exec:function(){return [];}};rx.constructor[Symbol.species]=function(){return splitter;};next=Symbol.search;assert.throws(Test262Error,function(){RegExp.prototype[Symbol.split].call(rx,'xyz');});next={valueOf:function(){throw new Test262Error('halt');}};assert.throws(Test262Error,function(){RegExp.prototype[Symbol.split].call(rx,'xyz');});"# = some false := by kernel_rfl

theorem bad_cursor : checked r#"var rx={constructor:function(){}};var log='';var k=0;var splitter={set lastIndex(v){k=v;log+=v+';';},get lastIndex(){return k;},exec:function(){k+=1;return ['z'];}};rx.constructor[Symbol.species]=function(){return splitter;};RegExp.prototype[Symbol.split].call(rx,'xyz');assert.sameValue(log,'0;0;1;');"# = some false := by kernel_rfl

end JsProof.Test262.RegExpSplitDynamic.Controls

#print axioms JsProof.Test262.RegExpSplitDynamic.Controls.bad_order
#print axioms JsProof.Test262.RegExpSplitDynamic.Controls.bad_missing
#print axioms JsProof.Test262.RegExpSplitDynamic.Controls.bad_limit
#print axioms JsProof.Test262.RegExpSplitDynamic.Controls.bad_size
#print axioms JsProof.Test262.RegExpSplitDynamic.Controls.bad_indices
#print axioms JsProof.Test262.RegExpSplitDynamic.Controls.bad_throw
#print axioms JsProof.Test262.RegExpSplitDynamic.Controls.bad_cursor
