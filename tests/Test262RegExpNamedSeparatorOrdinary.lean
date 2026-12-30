import Test262RegExpNamedSeparator
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpNamedSeparator.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpNamedSeparator.lexAll s | none
  let c ← RegExpNamedSeparator.parse ts
  return RegExpNamedSeparator.check c

theorem two_branches : checked r#"assert.compareArray("pmn".split(/(?<id>m)|(?<id>n)/),["p","m",undefined,"",undefined,"n",""]);"# = some true := by kernel_rfl
theorem second_first : checked r#"assert.compareArray("pnm".split(/(?<id>m)|(?<id>n)/),["p",undefined,"n","","m",undefined,""]);"# = some true := by kernel_rfl
theorem first_wins : checked r#"assert.compareArray("qm".split(/(?<p>.)|(?<p>q)/),["","q",undefined,"","m",undefined,""]);"# = some true := by kernel_rfl
theorem two_on_left : checked r#"assert.compareArray("qz".split(/(?<one>q)(?<two>z)|(?<one>w)/),["","q","z",undefined,""]);"# = some true := by kernel_rfl
theorem no_separator : checked r#"assert.compareArray("r".split(/(?<id>m)|(?<id>n)/),["r"]);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpNamedSeparator.Ordinary.two_branches
#print axioms JsProof.Test262.RegExpNamedSeparator.Ordinary.second_first
#print axioms JsProof.Test262.RegExpNamedSeparator.Ordinary.first_wins
#print axioms JsProof.Test262.RegExpNamedSeparator.Ordinary.two_on_left
#print axioms JsProof.Test262.RegExpNamedSeparator.Ordinary.no_separator

end JsProof.Test262.RegExpNamedSeparator.Ordinary
