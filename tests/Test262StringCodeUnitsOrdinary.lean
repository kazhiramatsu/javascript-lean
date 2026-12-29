import Test262StringCodeUnits
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringCodeUnits.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringCodeUnits.lexAll s | none
  let c ← StringCodeUnits.parse ts
  return StringCodeUnits.check c

theorem wrap : checked r#"if (String.fromCharCode(-131074).charCodeAt(0) !== 65534) {throw new Test262Error("unit " + (String.fromCharCode(-131074).charCodeAt(0)));}
"# = some true := by kernel_rfl
theorem boxed : checked r#"if (String.fromCharCode(new String(72)).charCodeAt(0) !== 72) {throw new Test262Error("unit " + (String.fromCharCode(new String(72)).charCodeAt(0)));}
"# = some true := by kernel_rfl
theorem fraction : checked r#"if (String.fromCharCode(new Number(-2.75)).charCodeAt(0) !== 65534) {throw new Test262Error("unit " + (String.fromCharCode(new Number(-2.75)).charCodeAt(0)));}
if (String.fromCharCode('65537.99').charCodeAt(0) !== 1) {throw new Test262Error("unit " + (String.fromCharCode('65537.99').charCodeAt(0)));}
"# = some true := by kernel_rfl
theorem position : checked r#"if (String.fromCodePoint(0x1F600).charCodeAt(1) !== 56832) {throw new Test262Error("unit " + (String.fromCodePoint(0x1F600).charCodeAt(1)));}
"# = some true := by kernel_rfl
theorem precedence : checked r#"if (String.fromCharCode({valueOf(){return 30;},toString(){throw new Test262Error();}}).charCodeAt(0) !== 30) {throw new Test262Error("unit " + (String.fromCharCode({valueOf(){return 30;},toString(){throw new Test262Error();}}).charCodeAt(0)));}
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringCodeUnits.Ordinary.wrap
#print axioms JsProof.Test262.StringCodeUnits.Ordinary.boxed
#print axioms JsProof.Test262.StringCodeUnits.Ordinary.fraction
#print axioms JsProof.Test262.StringCodeUnits.Ordinary.position
#print axioms JsProof.Test262.StringCodeUnits.Ordinary.precedence

end JsProof.Test262.StringCodeUnits.Ordinary
