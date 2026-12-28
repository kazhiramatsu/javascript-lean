import Test262RegExpCompileProperties
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpCompileProperties.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem excluded_shadow : accepted "var a=/p/g; var b=/q/i; var n=0; var bag={compile:{get:function(){n+=1;}}}; Object.defineProperties(a,bag); a.compile(b); assert.sameValue(n,0);" = false := by kernel_rfl

theorem excluded_duplicate : accepted "var a=/p/g; var b=/q/i; var n=0; var bag={global:{get:function(){n+=1;}},global:{get:function(){n+=1;}}}; Object.defineProperties(a,bag); a.compile(b); assert.sameValue(n,0);" = false := by kernel_rfl

theorem excluded_unknown : accepted "var a=/p/g; var b=/q/i; var n=0; var bag={global:{get:function(){m+=1;}}}; Object.defineProperties(a,bag); a.compile(b); assert.sameValue(n,0);" = false := by kernel_rfl

theorem excluded_exotic : accepted "var a=/p/g; var b=/q/i; var n=0; var bag={__proto__:{get:function(){n+=1;}}}; Object.defineProperties(a,bag); a.compile(b); assert.sameValue(n,0);" = false := by kernel_rfl

theorem excluded_bag : accepted "var a=/p/g; var b=/q/i; var n=0; var bag={global:{get:function(){n+=1;}}}; Object.defineProperties(a,other); a.compile(b); assert.sameValue(n,0);" = false := by kernel_rfl

theorem excluded_formal : accepted "var a=/p/g; var b=/q/i; var n=0; var bag={global:{get:function(n){n+=1;}}}; Object.defineProperties(a,bag); a.compile(b); assert.sameValue(n,0);" = false := by kernel_rfl

theorem excluded_side : accepted "var a=/p/g; var b=/q/i; var n=0; var bag={global:{get:function(){n+=1;b.compile(a);}}}; Object.defineProperties(a,bag); a.compile(b); assert.sameValue(n,0);" = false := by kernel_rfl

theorem excluded_separator : accepted "var a=/p/g; var b=/q/i; var n=0; var bag={global:{get:function(){n+ =1;}}}; Object.defineProperties(a,bag); a.compile(b); assert.sameValue(n,0);" = false := by kernel_rfl

end JsProof.Test262.RegExpCompileProperties.Boundary

#print axioms JsProof.Test262.RegExpCompileProperties.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpCompileProperties.Boundary.excluded_duplicate
#print axioms JsProof.Test262.RegExpCompileProperties.Boundary.excluded_unknown
#print axioms JsProof.Test262.RegExpCompileProperties.Boundary.excluded_exotic
#print axioms JsProof.Test262.RegExpCompileProperties.Boundary.excluded_bag
#print axioms JsProof.Test262.RegExpCompileProperties.Boundary.excluded_formal
#print axioms JsProof.Test262.RegExpCompileProperties.Boundary.excluded_side
#print axioms JsProof.Test262.RegExpCompileProperties.Boundary.excluded_separator
