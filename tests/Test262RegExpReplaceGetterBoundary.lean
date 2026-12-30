import Test262RegExpReplaceGetter
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpReplaceGetter.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpReplaceGetter.lexAll s | return false
  return (RegExpReplaceGetter.parse ts).isSome

theorem excluded_other_key : admitted r#"(function(){var x=/u/g;var table={get u(){x.compile("w");return "L";}};function toText(k){return table[x];}var answer=x[Symbol.replace]("uwu",toText);assert.sameValue(answer,"LwL");})();"# = false := by kernel_rfl
theorem excluded_not_called : admitted r#"(function(){var x=/u/g;var table={get u(){x.compile("w");return "L";}};function toText(k){return table[k];}var answer=x[Symbol.replace]("uwu",toText);assert.sameValue(answer,"LwL");});"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"(function(){var x=/u/g;var table={get u(){x.compile("w");return "L";}};function toText(table){return table[table];}var answer=x[Symbol.replace]("uwu",toText);assert.sameValue(answer,"LwL");})();"# = false := by kernel_rfl
theorem excluded_ordinary : admitted r#"(function(){var x=/u/g;var table={u(){x.compile("w");return "L";}};function toText(k){return table[k];}var answer=x[Symbol.replace]("uwu",toText);assert.sameValue(answer,"LwL");})();"# = false := by kernel_rfl
theorem excluded_wrong_base : admitted r#"(function(){var x=/u/g;var table={get u(){table.compile("w");return "L";}};function toText(k){return table[k];}var answer=x[Symbol.replace]("uwu",toText);assert.sameValue(answer,"LwL");})();"# = false := by kernel_rfl
theorem excluded_line : admitted r#"(function(){var x=/u/g;var table={get u(){x.compile("w");return "L";}};function toText(k){return
 table[k];}var answer=x[Symbol.replace]("uwu",toText);assert.sameValue(answer,"LwL");})();"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpReplaceGetter.Boundary.excluded_other_key
#print axioms JsProof.Test262.RegExpReplaceGetter.Boundary.excluded_not_called
#print axioms JsProof.Test262.RegExpReplaceGetter.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpReplaceGetter.Boundary.excluded_ordinary
#print axioms JsProof.Test262.RegExpReplaceGetter.Boundary.excluded_wrong_base
#print axioms JsProof.Test262.RegExpReplaceGetter.Boundary.excluded_line

end JsProof.Test262.RegExpReplaceGetter.Boundary
