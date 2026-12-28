import Test262RegExpStatement
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpStatement.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem block_tight : checked r#"{}/apple/i;"# = some true := by kernel_rfl

theorem block_value : checked r#"{size: 17}/yz/g;"# = some true := by kernel_rfl

theorem block_closed : checked r#"{item:0;} /item/ig;"# = some true := by kernel_rfl

theorem block_comment : checked r#"{}/* next */ /_2/m;"# = some true := by kernel_rfl

end JsProof.Test262.RegExpStatement.Controls

#print axioms JsProof.Test262.RegExpStatement.Controls.block_tight
#print axioms JsProof.Test262.RegExpStatement.Controls.block_value
#print axioms JsProof.Test262.RegExpStatement.Controls.block_closed
#print axioms JsProof.Test262.RegExpStatement.Controls.block_comment
