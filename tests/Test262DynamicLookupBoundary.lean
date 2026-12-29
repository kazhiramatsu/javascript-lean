import Test262DynamicLookup
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DynamicLookup.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DynamicLookup.lexAll s | return false
  return (DynamicLookup.parse ts).isSome

theorem excluded_shadow : admitted r#"var Function=Function.call(null,"return result;");assert.sameValue(Function(),undefined);"# = false := by kernel_rfl
theorem excluded_binder : admitted r#"var find=Function.call(this,"return absent;");try{find();throw new Test262Error("miss");}catch(ReferenceError){assert(failure instanceof ReferenceError);}"# = false := by kernel_rfl
theorem excluded_newline : admitted r#"var find=Function.call(this,"return absent;");try{find();throw
new Test262Error("miss");}catch(failure){assert(failure instanceof ReferenceError);}"# = false := by kernel_rfl
theorem excluded_unused : admitted r#"var find=Function.call(this,"return absent;");"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"var sky={spot:"local",spot:2};var read=Function.call(sky,"this.echo=\"open\";return this.spot;");var got=read();assert.sameValue(got,undefined);if(this.echo!=="open"&&sky.echo===undefined){throw new Test262Error("scope");}"# = false := by kernel_rfl
theorem excluded_foreign : admitted r#"var see=Function.call("arbitrary","return future;");assert.sameValue(see(),undefined);var future="stored";assert.sameValue(see(),"stored");future();"# = false := by kernel_rfl
theorem excluded_spaced : admitted r#"var sky={spot:"local",year:2};var read=Function.call(sky,"this.echo=\"open\";return this.spot;");var got=read();assert.sameValue(got,undefined);if(this.echo! =="open"&&sky.echo===undefined){throw new Test262Error("scope");}"# = false := by kernel_rfl

#print axioms JsProof.Test262.DynamicLookup.Boundary.excluded_shadow
#print axioms JsProof.Test262.DynamicLookup.Boundary.excluded_binder
#print axioms JsProof.Test262.DynamicLookup.Boundary.excluded_newline
#print axioms JsProof.Test262.DynamicLookup.Boundary.excluded_unused
#print axioms JsProof.Test262.DynamicLookup.Boundary.excluded_duplicate
#print axioms JsProof.Test262.DynamicLookup.Boundary.excluded_foreign
#print axioms JsProof.Test262.DynamicLookup.Boundary.excluded_spaced

end JsProof.Test262.DynamicLookup.Boundary
