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

theorem wrong_short : checked r#"var x=new RegExp("x{" + Number.MAX_SAFE_INTEGER + "}?"); assert(x.test("x"));"# = some false := by kernel_rfl

theorem wrong_zero : checked r#"var x=new RegExp("x{0,3}"); assert(!x.test("z"));"# = some false := by kernel_rfl

theorem wrong_last : checked r#"var x=new RegExp("t{2}"); assert(!x.test("xtt"));"# = some false := by kernel_rfl

theorem wrong_skip : checked r#"var x=new RegExp("K{3,4}"); assert(x.test("KKxK"));"# = some false := by kernel_rfl

end JsProof.Test262.RegExpWide.Controls

#print axioms JsProof.Test262.RegExpWide.Controls.wrong_short
#print axioms JsProof.Test262.RegExpWide.Controls.wrong_zero
#print axioms JsProof.Test262.RegExpWide.Controls.wrong_last
#print axioms JsProof.Test262.RegExpWide.Controls.wrong_skip
