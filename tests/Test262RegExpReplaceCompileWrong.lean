import Test262RegExpReplaceCompile
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpReplaceCompile.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpReplaceCompile.lexAll s | none
  let c ← RegExpReplaceCompile.parse ts
  return RegExpReplaceCompile.check c

theorem restarted : checked r#"var p=RegExp("z","g");var s=p[Symbol.replace]("zxz",function(){p.compile("x","g");return "U";});assert.sameValue(s,"UUz");"# = some false := by kernel_rfl
theorem drop_remaining : checked r#"var p=RegExp("z","g");var s=p[Symbol.replace]("zxz",function(){p.compile("x","g");return "U";});assert.sameValue(s,"UxU");p=RegExp("q","g");s="pqq".replace(p,function(){p.compile("u");return "K";});assert.sameValue(s,"pKq");"# = some false := by kernel_rfl
theorem miss_callback : checked r#"var c=RegExp("b","g");var z=c[Symbol.replace]("Q",function(){c.compile("Q");return "v";});assert.sameValue(z,"v");"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpReplaceCompile.Wrong.restarted
#print axioms JsProof.Test262.RegExpReplaceCompile.Wrong.drop_remaining
#print axioms JsProof.Test262.RegExpReplaceCompile.Wrong.miss_callback

end JsProof.Test262.RegExpReplaceCompile.Wrong
