import Test262RegExpCompileAlias
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpCompileAlias.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem wrong_pair : checked r#"var left=/x/,right=/x/; var out=left.compile(right); assert.sameValue(right,out);"# = some false := by kernel_rfl

theorem wrong_origin : checked r#"var a=/b/; var b=/q/g; b.lastIndex=1; a.compile(b); assert.sameValue(b.lastIndex,0);"# = some false := by kernel_rfl

theorem wrong_alias : checked r#"var a=/a/g,b=a; a.lastIndex=7; a.compile("s"); assert.sameValue(b.lastIndex,7);"# = some false := by kernel_rfl

theorem wrong_brand : checked r#"var a=/z/g; var b=a.compile("p"); a=/b/; assert.sameValue(a,b);"# = some false := by kernel_rfl

theorem wrong_sticky : checked r#"var x=/f/i; var y=x.compile("f",undefined); assert.sameValue(y.test("F"),true);"# = some false := by kernel_rfl

theorem wrong_flag : checked r#"var x=/f/i; var y=x.compile(); assert.sameValue(y.flags,new RegExp("f","i").flags);"# = some false := by kernel_rfl

end JsProof.Test262.RegExpCompileAlias.Controls

#print axioms JsProof.Test262.RegExpCompileAlias.Controls.wrong_pair
#print axioms JsProof.Test262.RegExpCompileAlias.Controls.wrong_origin
#print axioms JsProof.Test262.RegExpCompileAlias.Controls.wrong_alias
#print axioms JsProof.Test262.RegExpCompileAlias.Controls.wrong_brand
#print axioms JsProof.Test262.RegExpCompileAlias.Controls.wrong_sticky
#print axioms JsProof.Test262.RegExpCompileAlias.Controls.wrong_flag
