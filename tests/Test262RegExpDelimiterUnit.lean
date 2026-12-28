import Test262RegExpDelimiter
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpDelimiter.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem unit_control : checked r#"assert.sameValue(/a[\b]+b/g.exec("za\b\bb").index,1);"# = some true := by kernel_rfl

theorem unit_larger : checked r#"assert.sameValue(/[\b-A]+/.exec("x.AB")[0],".A");"# = some true := by kernel_rfl

theorem unit_negated : checked r#"assert.sameValue(/[^\[\b\]]+/.exec("[]\babc")[0],"abc");"# = some true := by kernel_rfl

theorem unit_bracket : checked r#"assert.sameValue(/[\]/]+/.exec("x/]z")[0],"/]");"# = some true := by kernel_rfl

theorem unit_hex : checked r#"assert.sameValue(/[\x2F\u005D]+/.exec("q]/")[0],"]/");"# = some true := by kernel_rfl

theorem unit_edge : checked r#"assert.sameValue(/\b[\b]/.exec("X\b").index,1);"# = some true := by kernel_rfl

end JsProof.Test262.RegExpDelimiter.Controls

#print axioms JsProof.Test262.RegExpDelimiter.Controls.unit_control
#print axioms JsProof.Test262.RegExpDelimiter.Controls.unit_larger
#print axioms JsProof.Test262.RegExpDelimiter.Controls.unit_negated
#print axioms JsProof.Test262.RegExpDelimiter.Controls.unit_bracket
#print axioms JsProof.Test262.RegExpDelimiter.Controls.unit_hex
#print axioms JsProof.Test262.RegExpDelimiter.Controls.unit_edge
