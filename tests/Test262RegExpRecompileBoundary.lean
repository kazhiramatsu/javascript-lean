import Test262RegExpRecompile
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpRecompile.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_shadow : accepted "var assert=/x/; assert.compile(\"p\");" = false := by kernel_rfl

theorem excluded_syntax : accepted "var SyntaxError=/x/; SyntaxError.compile(\"p\");" = false := by kernel_rfl

theorem excluded_accessor : accepted "var r=/x/; Object.defineProperty(r,\"lastIndex\",{get:function(){}});" = false := by kernel_rfl

theorem excluded_duplicate : accepted "var r=/x/; Object.defineProperty(r,\"lastIndex\",{value:0,value:1,writable:false});" = false := by kernel_rfl

theorem excluded_group : accepted "var r=/x/; assert.throws(SyntaxError,function(){r.compile(\"?\"); r.compile(\"Y\");});" = false := by kernel_rfl

theorem excluded_alias : accepted "var r=/x/; assert.throws(TypeError,function(){r.compile(other,\"y\");});" = false := by kernel_rfl

theorem excluded_spread : accepted "var r=/x/; r.compile(...args);" = false := by kernel_rfl

theorem excluded_trailing : accepted "var r=/x/; r.compile(\"s\"); unknown();" = false := by kernel_rfl

theorem excluded_getter : accepted "var r=/x/; assert.sameValue(r.source,new RegExp(\"s\").flags);" = false := by kernel_rfl

theorem excluded_unclosed : accepted "var r=/x/; assert.throws(SyntaxError,function(){r.compile(\"x\")" = false := by kernel_rfl

end JsProof.Test262.RegExpRecompile.Boundary

#print axioms JsProof.Test262.RegExpRecompile.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpRecompile.Boundary.excluded_syntax
#print axioms JsProof.Test262.RegExpRecompile.Boundary.excluded_accessor
#print axioms JsProof.Test262.RegExpRecompile.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpRecompile.Boundary.excluded_group
#print axioms JsProof.Test262.RegExpRecompile.Boundary.excluded_alias
#print axioms JsProof.Test262.RegExpRecompile.Boundary.excluded_spread
#print axioms JsProof.Test262.RegExpRecompile.Boundary.excluded_trailing
#print axioms JsProof.Test262.RegExpRecompile.Boundary.excluded_getter
#print axioms JsProof.Test262.RegExpRecompile.Boundary.excluded_unclosed
