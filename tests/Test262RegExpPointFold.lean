import Test262RegExpPoint
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpPoint.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem fold_iota : checked r#"assert(/[\u1fd3]/iu.test("\u0390"));assert(/\u0390/ui.test("\u1fd3"));"# = some true := by kernel_rfl

theorem fold_upsilon : checked r#"assert(/[\u1fe3]/ui.test("q\u03b0"));assert(!/[\u1fe3]/u.test("\u03b0"));"# = some true := by kernel_rfl

theorem fold_ligature : checked r#"assert(/\ufb05/ui.test("\ufb06"));assert(!/[\uFB05]/iu.test("st"));"# = some true := by kernel_rfl

theorem fold_anchored : checked r#"assert(!/[\u1fd3]/iuy.test("a\u0390"));assert(/[\u1fd3]/giu.test("a\u0390"));"# = some true := by kernel_rfl

end JsProof.Test262.RegExpPoint.Controls

#print axioms JsProof.Test262.RegExpPoint.Controls.fold_iota
#print axioms JsProof.Test262.RegExpPoint.Controls.fold_upsilon
#print axioms JsProof.Test262.RegExpPoint.Controls.fold_ligature
#print axioms JsProof.Test262.RegExpPoint.Controls.fold_anchored
