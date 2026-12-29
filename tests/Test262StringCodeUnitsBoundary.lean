import Test262StringCodeUnits
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringCodeUnits.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringCodeUnits.lexAll s | return false
  return (StringCodeUnits.parse ts).isSome

theorem excluded_extra : admitted r#"if (String.fromCharCode(4).charCodeAt(0) !== 4) {throw new Test262Error("unit " + (String.fromCharCode(4).charCodeAt(0)));}
sideEffect();
"# = false := by kernel_rfl
theorem excluded_indirect : admitted r#"if (String.fromCharCode(1).codePointAt(0) !== 1) {throw new Test262Error("unit " + (String.fromCharCode(1).charCodeAt(0)));}
"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"if (String.fromCharCode(Boolean).charCodeAt(0) !== 1) {throw new Test262Error("unit " + (String.fromCharCode(Boolean).charCodeAt(0)));}
"# = false := by kernel_rfl
theorem excluded_bad_bound : admitted r#"if (String.fromCharCode(1).charCodeAt(9007199254740992) !== 1) {throw new Test262Error("unit " + (String.fromCharCode(1).charCodeAt(9007199254740992)));}
"# = false := by kernel_rfl
theorem excluded_restricted : admitted r#"if (String.fromCharCode({valueOf: function(){return
2;}}).charCodeAt(0) !== 2) {throw new Test262Error("unit " + (String.fromCharCode({valueOf: function(){return
2;}}).charCodeAt(0)));}
"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringCodeUnits.Boundary.excluded_extra
#print axioms JsProof.Test262.StringCodeUnits.Boundary.excluded_indirect
#print axioms JsProof.Test262.StringCodeUnits.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringCodeUnits.Boundary.excluded_bad_bound
#print axioms JsProof.Test262.StringCodeUnits.Boundary.excluded_restricted

end JsProof.Test262.StringCodeUnits.Boundary
