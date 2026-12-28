import Test262RegExpWide
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpWide.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem limit_dynamic : checked r#"var p=new RegExp("X{" + Number.MAX_SAFE_INTEGER + "}","u"); assert(!p.test("XX"));"# = some true := by kernel_rfl

theorem limit_open : checked r#"var p=new RegExp("n{" + Number.MAX_SAFE_INTEGER + ",}?"); assert(!p.test("nnn"));"# = some true := by kernel_rfl

theorem limit_both : checked r#"var p=new RegExp("B{" + Number.MAX_SAFE_INTEGER + "," + Number.MAX_SAFE_INTEGER + "}"); assert(!p.test("xBx"));"# = some true := by kernel_rfl

theorem limit_maximum : checked r#"var x=new RegExp("Q{2,"+Number.MAX_SAFE_INTEGER+"}"); assert(x.test("QQ"));"# = some true := by kernel_rfl

theorem limit_above : checked r#"var q=new RegExp("a{4294967297,}?","u"); assert(!q.test("za"));"# = some true := by kernel_rfl

end JsProof.Test262.RegExpWide.Controls

#print axioms JsProof.Test262.RegExpWide.Controls.limit_dynamic
#print axioms JsProof.Test262.RegExpWide.Controls.limit_open
#print axioms JsProof.Test262.RegExpWide.Controls.limit_both
#print axioms JsProof.Test262.RegExpWide.Controls.limit_maximum
#print axioms JsProof.Test262.RegExpWide.Controls.limit_above
