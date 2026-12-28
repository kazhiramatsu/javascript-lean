import Test262RegExpSplitDynamic
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSplitDynamic.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_shadow : accepted "var rx={constructor:function(){}};var log='';var k=0;var splitter={set lastIndex(k){k=v;log+=v+';';},get lastIndex(){return k;},exec:function(){k+=1;return ['z'];}};rx.constructor[Symbol.species]=function(){return splitter;};RegExp.prototype[Symbol.split].call(rx,'xyz');assert.sameValue(log,'0;1;2;');" = false := by kernel_rfl

theorem excluded_wrong : accepted "var rx={constructor:function(){}};var pieces;var splitter={exec:function(){rx.lastIndex=1;return {length:{valueOf:function(){return 2.8;}},0:'q',1:'b',2:'z'};}};rx.constructor[Symbol.species]=function(){return splitter;};pieces=RegExp.prototype[Symbol.split].call(rx,'p');assert(Array.isArray(pieces));assert.sameValue(pieces.length,3);assert.sameValue(pieces[0],'');assert.sameValue(pieces[1],'b');assert.sameValue(pieces[2],'');" = false := by kernel_rfl

theorem excluded_unknown : accepted "var rx={constructor:function(){}};var calls=0;var pieces;rx.constructor[Symbol.species]=function(){return {exec:function(){other+=1;throw new Test262Error('halt');}};};pieces=RegExp.prototype[Symbol.split].call(rx,'xyz',0);assert(Array.isArray(pieces));assert.sameValue(pieces.length,0);assert.sameValue(calls,0);" = false := by kernel_rfl

theorem excluded_value : accepted "var rx={constructor:function(){}};var pieces;var splitter={set lastIndex(_) {},get lastIndex(){return {custom:function(){return 1.7;}};},exec:function(){return [];}};rx.constructor[Symbol.species]=function(){return splitter;};pieces=RegExp.prototype[Symbol.split].call(rx,'xyz');assert(Array.isArray(pieces));assert.sameValue(pieces.length,2);assert.sameValue(pieces[0],'');assert.sameValue(pieces[1],'yz');" = false := by kernel_rfl

theorem excluded_double_key : accepted "var rx={constructor:function(){}};var pieces;var splitter={exec:function(){splitter.lastIndex=1;return {length:{valueOf:function(){return 2.8;}},0:'q',0:'b',2:'z'};}};rx.constructor[Symbol.species]=function(){return splitter;};pieces=RegExp.prototype[Symbol.split].call(rx,'p');assert(Array.isArray(pieces));assert.sameValue(pieces.length,3);assert.sameValue(pieces[0],'');assert.sameValue(pieces[1],'b');assert.sameValue(pieces[2],'');" = false := by kernel_rfl

theorem excluded_variable : accepted "var rx={constructor:function(){}};var data={length:4,1:'ok',get 2(){throw new Test262Error('halt');}};var splitter={exec:function(){this.lastIndex=1;return rx;}};rx.constructor[Symbol.species]=function(){return splitter;};assert.throws(Test262Error,function(){RegExp.prototype[Symbol.split].call(rx,'xyz');});" = false := by kernel_rfl

theorem excluded_species : accepted "var rx={constructor:function(){}};var log='';var k=0;var splitter={set lastIndex(v){k=v;log+=v+';';},get lastIndex(){return k;},exec:function(){k+=1;return ['z'];}};rx.constructor[Symbol.match]=function(){return splitter;};RegExp.prototype[Symbol.split].call(rx,'xyz');assert.sameValue(log,'0;1;2;');" = false := by kernel_rfl

theorem excluded_different : accepted "var rx={constructor:function(){}};var calls=0;rx.constructor[Symbol.species]=function(){return {exec:function(){calls+=1;throw new Test262Error('halt');}};};assert.throws(Test262Error,function(){RegExp.prototype[Symbol.split].call(other,'');});assert.sameValue(calls,1);" = false := by kernel_rfl

theorem excluded_extra : accepted "var rx={constructor:function(){}};var data={length:4,1:'ok',get 2(){throw new Test262Error('halt');}};var pieces;var splitter={exec:function(){this.lastIndex=1;return data;}};rx.constructor[Symbol.species]=function(){return splitter;};pieces=RegExp.prototype[Symbol.split].call(rx,'xyz',2);assert(Array.isArray(pieces));assert.sameValue(pieces.length,2);assert.sameValue(pieces[0],'');assert.sameValue(pieces[1],'ok');false;" = false := by kernel_rfl

theorem excluded_opaque : accepted "var rx={constructor:function(){}};var data={length:4,1:'ok',get 2(){throw new TypeError('halt');}};var splitter={exec:function(){this.lastIndex=1;return data;}};rx.constructor[Symbol.species]=function(){return splitter;};assert.throws(Test262Error,function(){RegExp.prototype[Symbol.split].call(rx,'xyz');});" = false := by kernel_rfl

theorem excluded_observe : accepted "var rx={constructor:function(){}};var pieces;var splitter={exec:function(){splitter.lastIndex=1;return {length:{valueOf:function(){return 2.8;}},0:'q',1:'b',2:'z'};}};rx.constructor[Symbol.species]=function(){return splitter;};pieces=RegExp.prototype[Symbol.split].call(rx,'p');assert(Array.isArray(pieces));assert.sameValue(pieces.length,3);assert.sameValue(pieces[0],'');assert.sameValue(pieces[1],'b');assert.sameValue(pieces[2],'');assert.sameValue(pieces,3);" = false := by kernel_rfl

end JsProof.Test262.RegExpSplitDynamic.Boundary

#print axioms JsProof.Test262.RegExpSplitDynamic.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpSplitDynamic.Boundary.excluded_wrong
#print axioms JsProof.Test262.RegExpSplitDynamic.Boundary.excluded_unknown
#print axioms JsProof.Test262.RegExpSplitDynamic.Boundary.excluded_value
#print axioms JsProof.Test262.RegExpSplitDynamic.Boundary.excluded_double_key
#print axioms JsProof.Test262.RegExpSplitDynamic.Boundary.excluded_variable
#print axioms JsProof.Test262.RegExpSplitDynamic.Boundary.excluded_species
#print axioms JsProof.Test262.RegExpSplitDynamic.Boundary.excluded_different
#print axioms JsProof.Test262.RegExpSplitDynamic.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpSplitDynamic.Boundary.excluded_opaque
#print axioms JsProof.Test262.RegExpSplitDynamic.Boundary.excluded_observe
