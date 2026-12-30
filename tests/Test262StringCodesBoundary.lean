import Test262StringCodes
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringCodes.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringCodes.lexAll s | return false
  return (StringCodes.parse ts).isSome

theorem excluded_restricted : admitted r#"assert.sameValue(String.fromCharCode({valueOf:function(){return
33;}}),"!");
"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var String={}; assert.sameValue(String.fromCharCode(),"");
"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"assert.sameValue(String.fromCodePoint(66),"B"); unknown();
"# = false := by kernel_rfl
theorem excluded_duplicates : admitted r#"assert.sameValue(String.fromCharCode({valueOf: function(){return 65;},valueOf: function(){return 65;}}),"A");
"# = false := by kernel_rfl
theorem excluded_spread : admitted r#"assert.sameValue(String.fromCodePoint(...[65]),"A");
"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringCodes.Boundary.excluded_restricted
#print axioms JsProof.Test262.StringCodes.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringCodes.Boundary.excluded_extra
#print axioms JsProof.Test262.StringCodes.Boundary.excluded_duplicates
#print axioms JsProof.Test262.StringCodes.Boundary.excluded_spread

end JsProof.Test262.StringCodes.Boundary
