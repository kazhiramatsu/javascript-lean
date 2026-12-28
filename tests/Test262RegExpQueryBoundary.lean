import Test262RegExpQuery
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpQuery.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_method : accepted "assert.sameValue(/b/g[Symbol.match]('abb'),1);" = false := by kernel_rfl

theorem excluded_reference : accepted "var obj={toString:function(){return 'through';}};assert.sameValue(/ou/[Symbol.search](wrong),3);" = false := by kernel_rfl

theorem excluded_global : accepted "assert.sameValue(/b/g[Other.search]('abb'),1);" = false := by kernel_rfl

theorem excluded_array : accepted "assert.sameValue(/b/g[Symbol.search](['abb']),1);" = false := by kernel_rfl

theorem excluded_extra : accepted "assert.sameValue(/b/g[Symbol.search]('abb'),1);x();" = false := by kernel_rfl

theorem excluded_callback : accepted "var obj={toString:function(){throw new Test262Error();}};assert.throws(Test262Error,function(x){/q/[Symbol.search](obj);});assert.throws(TypeError,function(){/q/[Symbol.search](Symbol.search);});" = false := by kernel_rfl

theorem excluded_shadow : accepted "var arguments={toString:function(){throw new Test262Error();}};assert.throws(Test262Error,function(){/q/[Symbol.search](obj);});assert.throws(TypeError,function(){/q/[Symbol.search](Symbol.search);});" = false := by kernel_rfl

theorem excluded_receiver : accepted "assert.throws(TypeError,function(){RegExp[Symbol.search].call();});" = false := by kernel_rfl

theorem excluded_proto : accepted "assert.throws(TypeError,function(){RegExp.prototype[Symbol.search].apply(undefined);});" = false := by kernel_rfl

theorem excluded_sub_call : accepted "assert.throws(TypeError,function(){RegExp.prototype[Symbol.search].call(undefined,'s','t');});" = false := by kernel_rfl

end JsProof.Test262.RegExpQuery.Boundary

#print axioms JsProof.Test262.RegExpQuery.Boundary.excluded_method
#print axioms JsProof.Test262.RegExpQuery.Boundary.excluded_reference
#print axioms JsProof.Test262.RegExpQuery.Boundary.excluded_global
#print axioms JsProof.Test262.RegExpQuery.Boundary.excluded_array
#print axioms JsProof.Test262.RegExpQuery.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpQuery.Boundary.excluded_callback
#print axioms JsProof.Test262.RegExpQuery.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpQuery.Boundary.excluded_receiver
#print axioms JsProof.Test262.RegExpQuery.Boundary.excluded_proto
#print axioms JsProof.Test262.RegExpQuery.Boundary.excluded_sub_call
