import Test262ObjectIdentity
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ObjectIdentity.Ordinary

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← ObjectIdentity.parse ts
  return ObjectIdentity.check m helper p

theorem alias_box : checked .both false r#"var item=[];var alias=Object(item);assert.sameValue(Object.is(item,new Object(alias)),true);assert.sameValue(Object.is(Object(1),Object(1)),false);"# = some true := by kernel_rfl
theorem fresh_token : checked .both false r#"var mark=Symbol('z');assert.sameValue(Object.is(mark,mark),true);assert.sameValue(Object.is(mark,Symbol('z')),false);"# = some true := by kernel_rfl
theorem zero_nan : checked .both false r#"assert.sameValue(Object.is(NaN,NaN),true);assert.sameValue(Object.is(+0,-0),false);assert.sameValue(Object.is(0n,0),false);"# = some true := by kernel_rfl
theorem string_form : checked .both false r#"assert.sameValue(Object.is(String('z'),'z'),true);assert.sameValue(Object.is(new Object('z'),'z'),false);"# = some true := by kernel_rfl
theorem distinct_arrays : checked .both false r#"assert.sameValue(Object.is(Array(),new Array()),false);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.ObjectIdentity.Ordinary.alias_box
#print axioms JsProof.Test262.ObjectIdentity.Ordinary.fresh_token
#print axioms JsProof.Test262.ObjectIdentity.Ordinary.zero_nan
#print axioms JsProof.Test262.ObjectIdentity.Ordinary.string_form
#print axioms JsProof.Test262.ObjectIdentity.Ordinary.distinct_arrays
end JsProof.Test262.ObjectIdentity.Ordinary
