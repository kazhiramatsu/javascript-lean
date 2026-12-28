import Test262RegExpCompileCoercion
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCompileCoercion.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_lf : accepted "var s=Symbol(\"\"); var r=/ab/ig; var e={toString:function(){throw\nnew Test262Error();}}; assert.throws(Test262Error,function(){r.compile(e,s);});" = false := by kernel_rfl

theorem excluded_cr_comment : accepted "var s=Symbol(\"\"); var r=/ab/ig; var e={toString:function(){throw/*\r*/new Test262Error();}}; assert.throws(Test262Error,function(){r.compile(e,s);});" = false := by kernel_rfl

theorem excluded_shadow : accepted "var s=Symbol(\"\"); var r=/ab/ig; var Test262Error={toString:function(){throw new Test262Error();}}; assert.throws(Test262Error,function(){r.compile(e,s);});" = false := by kernel_rfl

theorem excluded_formal : accepted "var s=Symbol(\"\"); var r=/ab/ig; var e={toString:function(x){throw new Test262Error();}}; assert.throws(Test262Error,function(){r.compile(e,s);});" = false := by kernel_rfl

theorem excluded_mutation : accepted "var s=Symbol(\"\"); var r=/ab/ig; var e={toString:function(){r.lastIndex=2;throw new Test262Error();}}; assert.throws(Test262Error,function(){r.compile(e,s);});" = false := by kernel_rfl

theorem excluded_empty : accepted "var s=Symbol(\"\"); var r=/ab/ig; var e={toString:function(){throw 42;}}; assert.throws(Test262Error,function(){r.compile(e,s);});" = false := by kernel_rfl

theorem excluded_indirect : accepted "var s=Symbol(\"\"); var r=/ab/ig; var e={toString:function(){throw new Test262Error();}}; assert.throws(Test262Error,function(){r.compile(e,foreign);});" = false := by kernel_rfl

theorem excluded_arrow : accepted "var s=Symbol(\"\"); var r=/ab/ig; var e={toString:()=>{throw new Test262Error();}}; assert.throws(Test262Error,function(){r.compile(e,s);});" = false := by kernel_rfl

end JsProof.Test262.RegExpCompileCoercion.Boundary

#print axioms JsProof.Test262.RegExpCompileCoercion.Boundary.excluded_lf
#print axioms JsProof.Test262.RegExpCompileCoercion.Boundary.excluded_cr_comment
#print axioms JsProof.Test262.RegExpCompileCoercion.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpCompileCoercion.Boundary.excluded_formal
#print axioms JsProof.Test262.RegExpCompileCoercion.Boundary.excluded_mutation
#print axioms JsProof.Test262.RegExpCompileCoercion.Boundary.excluded_empty
#print axioms JsProof.Test262.RegExpCompileCoercion.Boundary.excluded_indirect
#print axioms JsProof.Test262.RegExpCompileCoercion.Boundary.excluded_arrow
