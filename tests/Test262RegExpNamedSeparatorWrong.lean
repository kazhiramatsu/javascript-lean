import Test262RegExpNamedSeparator
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpNamedSeparator.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpNamedSeparator.lexAll s | none
  let c ← RegExpNamedSeparator.parse ts
  return RegExpNamedSeparator.check c

theorem reversed : checked r#"assert.compareArray("pmn".split(/(?<id>m)|(?<id>n)/),["p",undefined,"m","",undefined,"n",""]);"# = some false := by kernel_rfl
theorem drop_unmatched : checked r#"assert.compareArray("pmn".split(/(?<id>m)|(?<id>n)/),["p","m","",undefined,"n",""]);"# = some false := by kernel_rfl
theorem wrong_edge : checked r#"assert.compareArray("pnm".split(/(?<id>m)|(?<id>n)/),["p",undefined,"n","","m",undefined,"x"]);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpNamedSeparator.Wrong.reversed
#print axioms JsProof.Test262.RegExpNamedSeparator.Wrong.drop_unmatched
#print axioms JsProof.Test262.RegExpNamedSeparator.Wrong.wrong_edge

end JsProof.Test262.RegExpNamedSeparator.Wrong
