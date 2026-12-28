import Test262RegExpProperties
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpProperties.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem query_presence : checked r#"assert.sameValue(RegExp.hasOwnProperty("prototype"),true);"# = some true := by kernel_rfl

theorem query_spelling : checked r#"assert.sameValue(RegExp.hasOwnProperty("prot\x6ftype"),true);"# = some true := by kernel_rfl

theorem query_wrong : checked r#"assert.sameValue(RegExp.hasOwnProperty("prototype"),false);"# = some false := by kernel_rfl

theorem query_getter : checked r#"var x={};var fn=Object.getOwnPropertyDescriptor(RegExp,Symbol.species).get;assert.sameValue(fn.call(x),x);"# = some true := by kernel_rfl

theorem query_identity : checked r#"var x={};var fn=Object.getOwnPropertyDescriptor(RegExp,Symbol.species).get;assert.sameValue(fn.call(x),fn);"# = some false := by kernel_rfl

end JsProof.Test262.RegExpProperties.Controls

#print axioms JsProof.Test262.RegExpProperties.Controls.query_presence
#print axioms JsProof.Test262.RegExpProperties.Controls.query_spelling
#print axioms JsProof.Test262.RegExpProperties.Controls.query_wrong
#print axioms JsProof.Test262.RegExpProperties.Controls.query_getter
#print axioms JsProof.Test262.RegExpProperties.Controls.query_identity
