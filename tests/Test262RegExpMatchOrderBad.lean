import Test262RegExpMatchOrder
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpMatchOrder.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem bad_early : checked r#"var ticks=0;Object.defineProperty(RegExp.prototype,Symbol.match,{get:function(){
++ticks;return false;}});var list=[];var src={get [Symbol.match](){list.push('m');return false;},get flags(){list.push('f');return {toString(){list.push('s');return 'g';}};},};RegExp.prototype[Symbol.matchAll].call(src,{toString(){list.push('a')}});assert.sameValue(0,ticks);assert.sameValue(list.length,4);assert.sameValue(list[0],'m');assert.sameValue(list[1],'f');assert.sameValue(list[2],'s');assert.sameValue(list[3],'m');"# = some false := by kernel_rfl

theorem bad_size : checked r#"var ticks=0;Object.defineProperty(RegExp.prototype,Symbol.match,{get:function(){
++ticks;return false;}});var list=[];var src={get [Symbol.match](){list.push('m');return false;},get flags(){list.push('f');return {toString(){list.push('s');return 'g';}};},};RegExp.prototype[Symbol.matchAll].call(src,{toString(){list.push('a')}});assert.sameValue(0,ticks);assert.sameValue(list.length,5);assert.sameValue(list[0],'a');assert.sameValue(list[1],'f');assert.sameValue(list[2],'s');assert.sameValue(list[3],'m');"# = some false := by kernel_rfl

theorem bad_internal : checked r#"var ticks=0;Object.defineProperty(RegExp.prototype,Symbol.match,{get:function(){
++ticks;return false;}});var list=[];var src={get [Symbol.match](){list.push('m');return false;},get flags(){list.push('f');return {toString(){list.push('s');return 'g';}};},};RegExp.prototype[Symbol.matchAll].call(src,{toString(){list.push('a')}});assert.sameValue(1,ticks);assert.sameValue(list.length,4);assert.sameValue(list[0],'a');assert.sameValue(list[1],'f');assert.sameValue(list[2],'s');assert.sameValue(list[3],'m');"# = some false := by kernel_rfl

theorem bad_flags : checked r#"var ticks=0;Object.defineProperty(RegExp.prototype,Symbol.match,{get:function(){
++ticks;return false;}});var list=[];var src={get [Symbol.match](){list.push('m');return false;},get flags(){list.push('f');return {toString(){list.push('m');return 'g';}};},};RegExp.prototype[Symbol.matchAll].call(src,{toString(){list.push('a')}});assert.sameValue(0,ticks);assert.sameValue(list.length,4);assert.sameValue(list[0],'a');assert.sameValue(list[1],'f');assert.sameValue(list[2],'s');assert.sameValue(list[3],'m');"# = some false := by kernel_rfl

end JsProof.Test262.RegExpMatchOrder.Controls

#print axioms JsProof.Test262.RegExpMatchOrder.Controls.bad_early
#print axioms JsProof.Test262.RegExpMatchOrder.Controls.bad_size
#print axioms JsProof.Test262.RegExpMatchOrder.Controls.bad_internal
#print axioms JsProof.Test262.RegExpMatchOrder.Controls.bad_flags
