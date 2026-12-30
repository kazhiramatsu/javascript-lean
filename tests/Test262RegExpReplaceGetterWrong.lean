import Test262RegExpReplaceGetter
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpReplaceGetter.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpReplaceGetter.lexAll s | none
  let c ← RegExpReplaceGetter.parse ts
  return RegExpReplaceGetter.check c

theorem rescanned : checked r#"(function(){var x=/u/g;var table={get u(){x.compile("w");return "L";}};function toText(k){return table[k];}var answer=x[Symbol.replace]("uwu",toText);assert.sameValue(answer,"LLu");})();"# = some false := by kernel_rfl
theorem lost_update : checked r#"(function(){var x=/u/g;var table={get u(){x.compile("w");return "L";}};function toText(k){return table[k];}var answer=x[Symbol.replace]("uwu",toText);assert.sameValue(answer,"Lwu");})();"# = some false := by kernel_rfl
theorem miss_change : checked r#"(function(){var x=/u/g;var table={get u(){x.compile("w");return "L";}};function toText(k){return table[k];}var answer=x[Symbol.replace]("www",toText);assert.sameValue(answer,"LLL");})();"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpReplaceGetter.Wrong.rescanned
#print axioms JsProof.Test262.RegExpReplaceGetter.Wrong.lost_update
#print axioms JsProof.Test262.RegExpReplaceGetter.Wrong.miss_change

end JsProof.Test262.RegExpReplaceGetter.Wrong
