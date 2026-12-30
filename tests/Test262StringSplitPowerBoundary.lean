import Test262StringSplitPower
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringSplitPower.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringSplitPower.lexAll s | return false
  return (StringSplitPower.parse ts).isSome

theorem excluded_detached : admitted r#"var txt='A'; var v=txt.split(undefined,2 * * 6); assert.sameValue(Array.isArray(v),true); assert.sameValue(v.length,1); assert.sameValue(v[0],txt);"# = false := by kernel_rfl
theorem excluded_compound : admitted r#"var txt='A'; var v=txt.split(undefined,2 **= 6); assert.sameValue(Array.isArray(v),true); assert.sameValue(v.length,1); assert.sameValue(v[0],txt);"# = false := by kernel_rfl
theorem excluded_large : admitted r#"var txt='A'; var v=txt.split(undefined,2 ** 54); assert.sameValue(Array.isArray(v),true); assert.sameValue(v.length,1); assert.sameValue(v[0],txt);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var Array='A'; var v=Array.split(undefined,true); assert.sameValue(Array.isArray(v),true); assert.sameValue(v.length,1); assert.sameValue(v[0],Array);"# = false := by kernel_rfl
theorem excluded_retarget : admitted r#"var txt='A'; var v=txt.split(undefined,true); assert.sameValue(Array.isArray(v),true); assert.sameValue(v.length,1); assert.sameValue(v[0],txt); w=txt.split(undefined,true); assert.sameValue(Array.isArray(v),true); assert.sameValue(v.length,1); assert.sameValue(v[0],txt);"# = false := by kernel_rfl
theorem excluded_separator : admitted r#"var txt='A'; var v=txt.split(null,0); assert.sameValue(Array.isArray(v),true); assert.sameValue(v.length,1); assert.sameValue(v[0],txt);"# = false := by kernel_rfl
theorem excluded_restricted : admitted r#"var txt='A'; var v=txt.split(undefined,{valueOf(){return
1;}}); assert.sameValue(Array.isArray(v),true); assert.sameValue(v.length,1); assert.sameValue(v[0],txt);"# = false := by kernel_rfl
theorem excluded_effects : admitted r#"var txt='A'; var v=txt.split(undefined,{valueOf(){v = 1; return 1;}}); assert.sameValue(Array.isArray(v),true); assert.sameValue(v.length,1); assert.sameValue(v[0],txt);"# = false := by kernel_rfl
theorem excluded_unobserved : admitted r#"var txt='A'; var v=txt.split(undefined,true); assert.sameValue(Array.isArray(v),true); assert.sameValue(v.length,1); assert.sameValue(v[0],txt);v=txt.split(undefined,1);"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringSplitPower.Boundary.excluded_detached
#print axioms JsProof.Test262.StringSplitPower.Boundary.excluded_compound
#print axioms JsProof.Test262.StringSplitPower.Boundary.excluded_large
#print axioms JsProof.Test262.StringSplitPower.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringSplitPower.Boundary.excluded_retarget
#print axioms JsProof.Test262.StringSplitPower.Boundary.excluded_separator
#print axioms JsProof.Test262.StringSplitPower.Boundary.excluded_restricted
#print axioms JsProof.Test262.StringSplitPower.Boundary.excluded_effects
#print axioms JsProof.Test262.StringSplitPower.Boundary.excluded_unobserved


/- A neighboring binary64 result changes ToUint32. These witnesses do
not assert that any particular approximation is a conforming choice. -/
theorem wraps : StringSplitOrder.uint (.ofNat (2^32)) = 0 := by kernel_rfl
theorem shifted : StringSplitOrder.uint (.ofNat (2^32+1)) = 1 := by kernel_rfl
theorem repeated :
    powers [⟨.power ⟨32,.plusOne⟩,true,1,true⟩,⟨.method .undef,true,0,false⟩,
      ⟨.power ⟨32,.unchanged⟩,true,0,false⟩] = [(2,32),(2,32)] := by kernel_rfl

#print axioms JsProof.Test262.StringSplitPower.Boundary.wraps
#print axioms JsProof.Test262.StringSplitPower.Boundary.shifted
#print axioms JsProof.Test262.StringSplitPower.Boundary.repeated

end JsProof.Test262.StringSplitPower.Boundary
