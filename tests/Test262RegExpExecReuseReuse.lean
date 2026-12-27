import Test262RegExpExecReuse
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpExecReuse.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem reuse_empty : checked r#"var it=/./g[Symbol.matchAll]('unit');var hit={get '0'(){return {toString(){return '';}};}};var owner;RegExp.prototype.exec=function(){owner=this;return hit;};var o=it.next();assert.sameValue(owner.lastIndex,1);assert.sameValue(o.value,hit);assert(!o.done);o=it.next();assert.sameValue(owner.lastIndex,2);assert.sameValue(o.value,hit);assert(!o.done);o=it.next();assert.sameValue(owner.lastIndex,3);assert.sameValue(o.value,hit);assert(!o.done);"# = some true := by kernel_rfl

theorem reuse_nonempty : checked r#"var it=/./g[Symbol.matchAll]('unit');var hit={get '0'(){return {toString(){return 'x';}};}};var owner;RegExp.prototype.exec=function(){owner=this;return hit;};var o=it.next();assert.sameValue(owner.lastIndex,0);assert.sameValue(o.value,hit);assert(!o.done);o=it.next();assert.sameValue(owner.lastIndex,0);assert.sameValue(o.value,hit);assert(!o.done);"# = some true := by kernel_rfl

theorem reuse_single : checked r#"var it=/./[Symbol.matchAll]('unit');var hit={get '0'(){return {toString(){return '';}};}};var owner;RegExp.prototype.exec=function(){owner=this;return hit;};var o=it.next();assert.sameValue(owner.lastIndex,0);assert.sameValue(o.value,hit);assert(!o.done);o=it.next();assert.sameValue(owner.lastIndex,0);assert.sameValue(o.value,undefined);assert(o.done);o=it.next();assert.sameValue(owner.lastIndex,0);assert.sameValue(o.value,undefined);assert(o.done);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpExecReuse.Controls

#print axioms JsProof.Test262.RegExpExecReuse.Controls.reuse_empty
#print axioms JsProof.Test262.RegExpExecReuse.Controls.reuse_nonempty
#print axioms JsProof.Test262.RegExpExecReuse.Controls.reuse_single
