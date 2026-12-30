import Test262RegExpNamedSeparator
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpNamedSeparator.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpNamedSeparator.lexAll s | return false
  return (RegExpNamedSeparator.parse ts).isSome

theorem excluded_same_arm : admitted r#"assert.compareArray("pmn".split(/(?<id>m)(?<id>n)/),["p","m",undefined,"",undefined,"n",""]);"# = false := by kernel_rfl
theorem excluded_invalid_name : admitted r#"assert.compareArray("pmn".split(/(?<2p>m)|(?<id>n)/),["p","m",undefined,"",undefined,"n",""]);"# = false := by kernel_rfl
theorem excluded_empty_branch : admitted r#"assert.compareArray("pmn".split(/(?<id>m)||(?<id>n)/),["p","m",undefined,"",undefined,"n",""]);"# = false := by kernel_rfl
theorem excluded_flag : admitted r#"assert.compareArray("pmn".split(/(?<id>m)|(?<id>n)/g),["p","m",undefined,"",undefined,"n",""]);"# = false := by kernel_rfl
theorem excluded_unicode : admitted r#"assert.compareArray("pmn".split(/(?<id>m)|(?<id>n)/u),["p","m",undefined,"",undefined,"n",""]);"# = false := by kernel_rfl
theorem excluded_nested : admitted r#"assert.compareArray("pmn".split(/(?<id>(m))|(?<id>n)/),["p","m",undefined,"",undefined,"n",""]);"# = false := by kernel_rfl
theorem excluded_unknown : admitted r#"assert.compareArray("pmn".split(/(?<id>m)|(?<id>n)/),["p","m",other,"",undefined,"n",""]);"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"assert.compareArray("pmn".split(/(?<id>m)|(?<id>n)/),["p","m",undefined,"",undefined,"n",""]);z();"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpNamedSeparator.Boundary.excluded_same_arm
#print axioms JsProof.Test262.RegExpNamedSeparator.Boundary.excluded_invalid_name
#print axioms JsProof.Test262.RegExpNamedSeparator.Boundary.excluded_empty_branch
#print axioms JsProof.Test262.RegExpNamedSeparator.Boundary.excluded_flag
#print axioms JsProof.Test262.RegExpNamedSeparator.Boundary.excluded_unicode
#print axioms JsProof.Test262.RegExpNamedSeparator.Boundary.excluded_nested
#print axioms JsProof.Test262.RegExpNamedSeparator.Boundary.excluded_unknown
#print axioms JsProof.Test262.RegExpNamedSeparator.Boundary.excluded_extra

end JsProof.Test262.RegExpNamedSeparator.Boundary
