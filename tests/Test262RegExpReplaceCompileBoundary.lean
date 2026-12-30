import Test262RegExpReplaceCompile
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpReplaceCompile.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpReplaceCompile.lexAll s | return false
  return (RegExpReplaceCompile.parse ts).isSome

theorem excluded_split_line : admitted r#"var p=RegExp("z","g");var s=p[Symbol.replace]("zxz",function(){p.compile("x","g");return
"U";});assert.sameValue(s,"UxU");"# = false := by kernel_rfl
theorem excluded_method : admitted r#"var p=RegExp("z","g");var s=p[Symbol.replace]("zxz",function(){s.compile("x","g");return "U";});assert.sameValue(s,"UxU");"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var Symbol=RegExp("z","g");var s=Symbol[Symbol.replace]("zxz",function(){Symbol.compile("x","g");return "U";});assert.sameValue(s,"UxU");"# = false := by kernel_rfl
theorem excluded_wrong_slot : admitted r#"var p=RegExp("z","g");var s=p[Symbol.replace]("zxz",function(){p.compile("x","g");return "U";});assert.sameValue(s,"UxU");p=RegExp("q","g");t="pqq".replace(p,function(){p.compile("u");return "K";});assert.sameValue(s,"pKK");"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"var p=RegExp("z","g");var s=p[Symbol.replace]("zxz",function(){p.compile("x","g");q();return "U";});assert.sameValue(s,"UxU");"# = false := by kernel_rfl
theorem excluded_flag : admitted r#"var p=RegExp("z","y");var s=p[Symbol.replace]("zxz",function(){p.compile("x","g");return "U";});assert.sameValue(s,"UxU");"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpReplaceCompile.Boundary.excluded_split_line
#print axioms JsProof.Test262.RegExpReplaceCompile.Boundary.excluded_method
#print axioms JsProof.Test262.RegExpReplaceCompile.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpReplaceCompile.Boundary.excluded_wrong_slot
#print axioms JsProof.Test262.RegExpReplaceCompile.Boundary.excluded_extra
#print axioms JsProof.Test262.RegExpReplaceCompile.Boundary.excluded_flag

end JsProof.Test262.RegExpReplaceCompile.Boundary
