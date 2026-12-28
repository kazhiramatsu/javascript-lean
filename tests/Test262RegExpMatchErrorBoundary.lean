import Test262RegExpMatchError
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpMatchError.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_arrow : accepted "var item=/./;item.constructor={[Symbol.species]:()=>{throw new Test262Error('sentinel');}};assert.throws(Test262Error,function(){item[Symbol.matchAll]('s');});" = false := by kernel_rfl

theorem excluded_brand : accepted "var item={get [Symbol.matchAll](){throw new Test262Error('sentinel');}};assert.throws(Test262Error,function(){RegExp.prototype[Symbol.matchAll].call(item,'s');});" = false := by kernel_rfl

theorem excluded_unbound : accepted "var item=/./;other.lastIndex={valueOf(){throw new Test262Error('sentinel');}};assert.throws(Test262Error,function(){item[Symbol.matchAll]('s');});" = false := by kernel_rfl

theorem excluded_descriptor : accepted "var item=/./;Object.defineProperty(item,'global',{get(){throw new Test262Error('sentinel');}});assert.throws(Test262Error,function(){item[Symbol.matchAll]('s');});" = false := by kernel_rfl

theorem excluded_new_line : accepted "var item={toString(){throw\nnew Test262Error('sentinel');}};assert.throws(Test262Error,function(){RegExp.prototype[Symbol.matchAll].call(item,'s');});" = false := by kernel_rfl

theorem excluded_flag : accepted "var item=/./gg;item.lastIndex={valueOf(){throw new Test262Error('sentinel');}};assert.throws(Test262Error,function(){item[Symbol.matchAll]('s');});" = false := by kernel_rfl

theorem excluded_trailing : accepted "var item=/./;Object.defineProperty(item,'constructor',{get(){throw new Test262Error('sentinel');}});assert.throws(Test262Error,function(){item[Symbol.matchAll]('s');});item.foo();" = false := by kernel_rfl

end JsProof.Test262.RegExpMatchError.Boundary

#print axioms JsProof.Test262.RegExpMatchError.Boundary.excluded_arrow
#print axioms JsProof.Test262.RegExpMatchError.Boundary.excluded_brand
#print axioms JsProof.Test262.RegExpMatchError.Boundary.excluded_unbound
#print axioms JsProof.Test262.RegExpMatchError.Boundary.excluded_descriptor
#print axioms JsProof.Test262.RegExpMatchError.Boundary.excluded_new_line
#print axioms JsProof.Test262.RegExpMatchError.Boundary.excluded_flag
#print axioms JsProof.Test262.RegExpMatchError.Boundary.excluded_trailing
