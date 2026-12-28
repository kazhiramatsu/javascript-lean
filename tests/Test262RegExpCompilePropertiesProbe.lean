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

theorem probe_left : checked r#"var a=/p/g; var b=/q/i; var n=0; var bag={global:{get:function(){n+=1;}}}; Object.defineProperties(a,bag); a.compile(b); assert.sameValue(n,0);"# = some true := by kernel_rfl

theorem probe_right : checked r#"var a=/p/g; var b=/q/i; var n=0; var bag={source:{get:function(){n+=1;}},flags:{get:function(){n+=1;}}}; Object.defineProperties(b,bag); a.compile(b); assert.sameValue(n,0);"# = some true := by kernel_rfl

theorem probe_self : checked r#"var a=/p/g; var b=/q/i; var n=0; var bag={hasIndices:{get:function(){n+=1;}}}; Object.defineProperties(a,bag); a.compile(a); assert.sameValue(n,0);"# = some true := by kernel_rfl

theorem probe_both : checked r#"var a=/p/g; var b=/q/i; var n=0; var bag={ignoreCase:{get:function(){n+=1;}},sticky:{get:function(){n+=1;}}}; Object.defineProperties(b,bag); Object.defineProperties(a,bag); a.compile(b); b.compile(a); assert.sameValue(n,0);"# = some true := by kernel_rfl

theorem probe_reuse : checked r#"var a=/p/g; var b=/q/i; var n=0; var bag={unicode:{get:function(){n+=1;}},source:{get:function(){n+=1;}}}; Object.defineProperties(b,bag); Object.defineProperties(b,bag); b.compile(b); assert.sameValue(n,0);"# = some true := by kernel_rfl

theorem probe_each : checked r#"var x=/v/g; var y=/p/; var u=0; var v=0; var obj={flags:{get:function(){u+=1;}},global:{get:function(){v+=1;}}}; Object.defineProperties(x,obj); Object.defineProperties(y,obj); x.compile(y); x.compile(x); assert.sameValue(u,0); assert.sameValue(v,0);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpCompileProperties.Controls

#print axioms JsProof.Test262.RegExpCompileProperties.Controls.probe_left
#print axioms JsProof.Test262.RegExpCompileProperties.Controls.probe_right
#print axioms JsProof.Test262.RegExpCompileProperties.Controls.probe_self
#print axioms JsProof.Test262.RegExpCompileProperties.Controls.probe_both
#print axioms JsProof.Test262.RegExpCompileProperties.Controls.probe_reuse
#print axioms JsProof.Test262.RegExpCompileProperties.Controls.probe_each
