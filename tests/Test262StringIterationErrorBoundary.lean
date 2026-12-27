import Test262StringIterationError
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringIterationError.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_alias : accepted "var val={toString:function(){throw new Test262Error('hit');}};assert.throws(Test262Error,function(){String.prototype[Symbol.iterator].call(notVal);});" = false := by kernel_rfl

theorem excluded_key : accepted "var val={toString:function(){throw new Test262Error('hit');}};assert.throws(Test262Error,function(){String.prototype[Symbol.matchAll].call(val);});" = false := by kernel_rfl

theorem excluded_duplicate : accepted "var val={toString:null,toString:function(){throw new Test262Error('hit');}};assert.throws(Test262Error,function(){String.prototype[Symbol.iterator].call(val);});" = false := by kernel_rfl

theorem excluded_trailing : accepted "var val={toString:function(){throw new Test262Error('hit');}};assert.throws(Test262Error,function(){String.prototype[Symbol.iterator].call(val);});assert(false);" = false := by kernel_rfl

theorem excluded_counter : accepted "var val={toString:function(){count++;throw new Test262Error('hit');}};assert.throws(Test262Error,function(){String.prototype[Symbol.iterator].call(val);});" = false := by kernel_rfl

theorem excluded_line : accepted "var count=0;var val={toString(){count\n++;return {};},valueOf(){count++;throw new Test262Error('hit');}};assert.throws(Test262Error,function(){String.prototype[Symbol.iterator].call(val);});assert.sameValue(count,2);" = false := by kernel_rfl

theorem excluded_abrupt : accepted "var val={toString:function(){throw\nnew Test262Error('hit');}};assert.throws(Test262Error,function(){String.prototype[Symbol.iterator].call(val);});" = false := by kernel_rfl

end JsProof.Test262.StringIterationError.Boundary

#print axioms JsProof.Test262.StringIterationError.Boundary.excluded_alias
#print axioms JsProof.Test262.StringIterationError.Boundary.excluded_key
#print axioms JsProof.Test262.StringIterationError.Boundary.excluded_duplicate
#print axioms JsProof.Test262.StringIterationError.Boundary.excluded_trailing
#print axioms JsProof.Test262.StringIterationError.Boundary.excluded_counter
#print axioms JsProof.Test262.StringIterationError.Boundary.excluded_line
#print axioms JsProof.Test262.StringIterationError.Boundary.excluded_abrupt
