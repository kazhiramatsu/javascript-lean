import Test262RegExpExecReuse
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpExecReuse.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_wrong_index : accepted "var it=/./g[Symbol.matchAll]('unit');var hit={get '1'(){return {toString(){return '';}};}};var owner;RegExp.prototype.exec=function(){owner=this;return hit;};var o=it.next();assert.sameValue(owner.lastIndex,1);assert.sameValue(o.value,hit);assert(!o.done);o=it.next();assert.sameValue(owner.lastIndex,2);assert.sameValue(o.value,hit);assert(!o.done);o=it.next();assert.sameValue(owner.lastIndex,3);assert.sameValue(o.value,hit);assert(!o.done);" = false := by kernel_rfl

theorem excluded_param : accepted "var it=/./g[Symbol.matchAll]('unit');var hit={get '0'(){return {toString(y){return '';}};}};var owner;RegExp.prototype.exec=function(){owner=this;return hit;};var o=it.next();assert.sameValue(owner.lastIndex,1);assert.sameValue(o.value,hit);assert(!o.done);o=it.next();assert.sameValue(owner.lastIndex,2);assert.sameValue(o.value,hit);assert(!o.done);o=it.next();assert.sameValue(owner.lastIndex,3);assert.sameValue(o.value,hit);assert(!o.done);" = false := by kernel_rfl

theorem excluded_capture : accepted "var it=/./g[Symbol.matchAll]('unit');var hit={get '0'(){return {toString(){return '';}};}};var owner;RegExp.prototype.exec=function(){owner=hit;return hit;};var o=it.next();assert.sameValue(owner.lastIndex,1);assert.sameValue(o.value,hit);assert(!o.done);o=it.next();assert.sameValue(owner.lastIndex,2);assert.sameValue(o.value,hit);assert(!o.done);o=it.next();assert.sameValue(owner.lastIndex,3);assert.sameValue(o.value,hit);assert(!o.done);" = false := by kernel_rfl

theorem excluded_shadow : accepted "var it=/./g[Symbol.matchAll]('unit');var hit={get '0'(){return {toString(){return '';}};}};var hit;RegExp.prototype.exec=function(){hit=this;return hit;};var o=it.next();assert.sameValue(hit.lastIndex,1);assert.sameValue(o.value,hit);assert(!o.done);o=it.next();assert.sameValue(hit.lastIndex,2);assert.sameValue(o.value,hit);assert(!o.done);o=it.next();assert.sameValue(hit.lastIndex,3);assert.sameValue(o.value,hit);assert(!o.done);" = false := by kernel_rfl

theorem excluded_line : accepted "var it=/./g[Symbol.matchAll]('unit');var hit={get '0'(){return\r\n{toString(){return '';}};}};var owner;RegExp.prototype.exec=function(){owner=this;return hit;};var o=it.next();assert.sameValue(owner.lastIndex,1);assert.sameValue(o.value,hit);assert(!o.done);o=it.next();assert.sameValue(owner.lastIndex,2);assert.sameValue(o.value,hit);assert(!o.done);o=it.next();assert.sameValue(owner.lastIndex,3);assert.sameValue(o.value,hit);assert(!o.done);" = false := by kernel_rfl

theorem excluded_later : accepted "var it=/./g[Symbol.matchAll]('unit');var hit={get '0'(){return {toString(){return '';}};}};var owner;RegExp.prototype.exec=function(){owner=this;return hit;};var o=it.next();assert.sameValue(owner.lastIndex,1);assert.sameValue(o.value,hit);assert(!o.done);o=it.next();assert.sameValue(owner.lastIndex,2);assert.sameValue(o.value,hit);assert(!o.done);o=it.next();assert.sameValue(owner.lastIndex,3);assert.sameValue(o.value,hit);assert(!o.done);o=it.next();" = false := by kernel_rfl

end JsProof.Test262.RegExpExecReuse.Boundary

#print axioms JsProof.Test262.RegExpExecReuse.Boundary.excluded_wrong_index
#print axioms JsProof.Test262.RegExpExecReuse.Boundary.excluded_param
#print axioms JsProof.Test262.RegExpExecReuse.Boundary.excluded_capture
#print axioms JsProof.Test262.RegExpExecReuse.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpExecReuse.Boundary.excluded_line
#print axioms JsProof.Test262.RegExpExecReuse.Boundary.excluded_later
