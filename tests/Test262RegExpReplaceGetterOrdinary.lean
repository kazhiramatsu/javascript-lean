import Test262RegExpReplaceGetter
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpReplaceGetter.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpReplaceGetter.lexAll s | none
  let c ← RegExpReplaceGetter.parse ts
  return RegExpReplaceGetter.check c

theorem table : checked r#"(function(){var x=/u/g;var table={get u(){x.compile("w");return "L";}};function toText(k){return table[k];}var answer=x[Symbol.replace]("uwu",toText);assert.sameValue(answer,"LwL");})();"# = some true := by kernel_rfl
theorem brackets : checked r#"(function(){var x=/u/g;var table={get u(){x.compile("w","y");return "$&";}};function toText(k){return table[k];}var answer=x[Symbol.replace]("uwu",toText);assert.sameValue(answer,"$&w$&");})();"# = some true := by kernel_rfl
theorem miss : checked r#"(function(){var x=/u/g;var table={get u(){x.compile("w");return "L";}};function toText(k){return table[k];}var answer=x[Symbol.replace]("www",toText);assert.sameValue(answer,"www");})();"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpReplaceGetter.Ordinary.table
#print axioms JsProof.Test262.RegExpReplaceGetter.Ordinary.brackets
#print axioms JsProof.Test262.RegExpReplaceGetter.Ordinary.miss

end JsProof.Test262.RegExpReplaceGetter.Ordinary
