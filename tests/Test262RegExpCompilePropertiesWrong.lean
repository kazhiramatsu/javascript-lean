import Test262RegExpCompileProperties
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpCompileProperties.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem wrong_count : checked r#"var a=/p/g; var b=/q/i; var n=0; var bag={source:{get:function(){n+=1;}}}; Object.defineProperties(b,bag); a.compile(b); assert.sameValue(n,1);"# = some false := by kernel_rfl

theorem wrong_multi : checked r#"var a=/p/g; var b=/q/i; var n=0; var bag={unicodeSets:{get:function(){n+=1;}},multiline:{get:function(){n+=1;}}}; Object.defineProperties(b,bag); b.compile(b); b.compile(a); assert.sameValue(n,2);"# = some false := by kernel_rfl

theorem wrong_flags : checked r#"var a=/p/g; var b=/q/i; var n=0; var bag={flags:{get:function(){n+=1;}}}; Object.defineProperties(a,bag); Object.defineProperties(b,bag); a.compile(a); assert.sameValue(n,1);"# = some false := by kernel_rfl

theorem wrong_early : checked r#"var a=/p/g; var b=/q/i; var n=0; var bag={dotAll:{get:function(){n+=1;}}}; Object.defineProperties(a,bag); b.compile(a); assert.sameValue(n,1);"# = some false := by kernel_rfl

end JsProof.Test262.RegExpCompileProperties.Controls

#print axioms JsProof.Test262.RegExpCompileProperties.Controls.wrong_count
#print axioms JsProof.Test262.RegExpCompileProperties.Controls.wrong_multi
#print axioms JsProof.Test262.RegExpCompileProperties.Controls.wrong_flags
#print axioms JsProof.Test262.RegExpCompileProperties.Controls.wrong_early
