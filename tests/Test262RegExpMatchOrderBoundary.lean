import Test262RegExpMatchOrder
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpMatchOrder.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_spaced : accepted "var ticks=0;Object.defineProperty(RegExp.prototype,Symbol.match,{get:function(){\n+ +ticks;return false;}});var list=[];var src={get [Symbol.match](){list.push('m');return false;},get flags(){list.push('f');return {toString(){list.push('s');return 'g';}};},};RegExp.prototype[Symbol.matchAll].call(src,{toString(){list.push('a')}});assert.sameValue(0,ticks);assert.sameValue(list.length,4);assert.sameValue(list[0],'a');assert.sameValue(list[1],'f');assert.sameValue(list[2],'s');assert.sameValue(list[3],'m');" = false := by kernel_rfl

theorem excluded_wrong_binding : accepted "var ticks=0;Object.defineProperty(RegExp.prototype,Symbol.match,{get:function(){\n++list;return false;}});var list=[];var src={get [Symbol.match](){list.push('m');return false;},get flags(){list.push('f');return {toString(){list.push('s');return 'g';}};},};RegExp.prototype[Symbol.matchAll].call(src,{toString(){list.push('a')}});assert.sameValue(0,ticks);assert.sameValue(list.length,4);assert.sameValue(list[0],'a');assert.sameValue(list[1],'f');assert.sameValue(list[2],'s');assert.sameValue(list[3],'m');" = false := by kernel_rfl

theorem excluded_selector : accepted "var ticks=0;Object.defineProperty(RegExp.prototype,Symbol.match,{get:function(){\n++ticks;return false;}});var list=[];var src={get [Symbol.matchAll](){list.push('m');return false;},get flags(){list.push('f');return {toString(){list.push('s');return 'g';}};},};RegExp.prototype[Symbol.matchAll].call(src,{toString(){list.push('a')}});assert.sameValue(0,ticks);assert.sameValue(list.length,4);assert.sameValue(list[0],'a');assert.sameValue(list[1],'f');assert.sameValue(list[2],'s');assert.sameValue(list[3],'m');" = false := by kernel_rfl

theorem excluded_shadow : accepted "var ticks=0;Object.defineProperty(RegExp.prototype,Symbol.match,{get:function(){\n++ticks;return false;}});var list=[];var Symbol={get [Symbol.match](){list.push('m');return false;},get flags(){list.push('f');return {toString(){list.push('s');return 'g';}};},};RegExp.prototype[Symbol.matchAll].call(Symbol,{toString(){list.push('a')}});assert.sameValue(0,ticks);assert.sameValue(list.length,4);assert.sameValue(list[0],'a');assert.sameValue(list[1],'f');assert.sameValue(list[2],'s');assert.sameValue(list[3],'m');" = false := by kernel_rfl

theorem excluded_array : accepted "var ticks=0;Object.defineProperty(RegExp.prototype,Symbol.match,{get:function(){\n++ticks;return false;}});var list={};var src={get [Symbol.match](){list.push('m');return false;},get flags(){list.push('f');return {toString(){list.push('s');return 'g';}};},};RegExp.prototype[Symbol.matchAll].call(src,{toString(){list.push('a')}});assert.sameValue(0,ticks);assert.sameValue(list.length,4);assert.sameValue(list[0],'a');assert.sameValue(list[1],'f');assert.sameValue(list[2],'s');assert.sameValue(list[3],'m');" = false := by kernel_rfl

theorem excluded_different_call : accepted "var ticks=0;Object.defineProperty(RegExp.prototype,Symbol.match,{get:function(){\n++ticks;return false;}});var list=[];var src={get [Symbol.match](){list.push('m');return false;},get flags(){list.push('f');return {toString(){list.push('s');return 'g';}};},};RegExp.prototype[Symbol.match].call(src,{toString(){list.push('a')}});assert.sameValue(0,ticks);assert.sameValue(list.length,4);assert.sameValue(list[0],'a');assert.sameValue(list[1],'f');assert.sameValue(list[2],'s');assert.sameValue(list[3],'m');" = false := by kernel_rfl

theorem excluded_counter : accepted "var ticks=0;Object.defineProperty(RegExp.prototype,Symbol.match,{get:function(){\n++ticks;return false;}});var list=[];var src={get [Symbol.match](){list.push('m');return false;},get flags(){list.push('f');return {toString(){list.push('s');return 'g';}};},};RegExp.prototype[Symbol.matchAll].call(src,{toString(){list.push('a')}});assert.sameValue(0,src);assert.sameValue(list.length,4);assert.sameValue(list[0],'a');assert.sameValue(list[1],'f');assert.sameValue(list[2],'s');assert.sameValue(list[3],'m');" = false := by kernel_rfl

theorem excluded_asi : accepted "var ticks=0;Object.defineProperty(RegExp.prototype,Symbol.match,{get:function(){\n++ticks;return false;}});var list=[];var src={get [Symbol.match](){list.push('m');return false;},get flags(){list.push('f');return {toString(){list.push('s');return\n'g';}};},};RegExp.prototype[Symbol.matchAll].call(src,{toString(){list.push('a')}});assert.sameValue(0,ticks);assert.sameValue(list.length,4);assert.sameValue(list[0],'a');assert.sameValue(list[1],'f');assert.sameValue(list[2],'s');assert.sameValue(list[3],'m');" = false := by kernel_rfl

theorem excluded_suffix : accepted "var ticks=0;Object.defineProperty(RegExp.prototype,Symbol.match,{get:function(){\n++ticks;return false;}});var list=[];var src={get [Symbol.match](){list.push('m');return false;},get flags(){list.push('f');return {toString(){list.push('s');return 'g';}};},};RegExp.prototype[Symbol.matchAll].call(src,{toString(){list.push('a')}});assert.sameValue(0,ticks);assert.sameValue(list.length,4);assert.sameValue(list[0],'a');assert.sameValue(list[1],'f');assert.sameValue(list[2],'s');assert.sameValue(list[3],'m');ticks=0;" = false := by kernel_rfl

end JsProof.Test262.RegExpMatchOrder.Boundary

#print axioms JsProof.Test262.RegExpMatchOrder.Boundary.excluded_spaced
#print axioms JsProof.Test262.RegExpMatchOrder.Boundary.excluded_wrong_binding
#print axioms JsProof.Test262.RegExpMatchOrder.Boundary.excluded_selector
#print axioms JsProof.Test262.RegExpMatchOrder.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpMatchOrder.Boundary.excluded_array
#print axioms JsProof.Test262.RegExpMatchOrder.Boundary.excluded_different_call
#print axioms JsProof.Test262.RegExpMatchOrder.Boundary.excluded_counter
#print axioms JsProof.Test262.RegExpMatchOrder.Boundary.excluded_asi
#print axioms JsProof.Test262.RegExpMatchOrder.Boundary.excluded_suffix
