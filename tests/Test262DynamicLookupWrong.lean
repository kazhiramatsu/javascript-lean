import Test262DynamicLookup
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DynamicLookup.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DynamicLookup.lexAll s | none
  let c ← DynamicLookup.parse ts
  return DynamicLookup.check c

theorem wrong_missing : checked r#"var find=Function.call(this,"return absent;");try{find();throw new Test262Error("miss");}catch(failure){assert(failure instanceof ReferenceError);}var absent=4;"# = some false := by kernel_rfl
theorem captured : checked r#"var see=Function.call("arbitrary","return future;");assert.sameValue(see(),undefined);var future="stored";assert.sameValue(see(),undefined);"# = some false := by kernel_rfl
theorem receiver_wrong : checked r#"var sky={spot:"local",year:2};var read=Function.call(sky,"this.echo=\"open\";return this.spot;");var got=read();assert.sameValue(got,"local");if(this.echo!=="open"&&sky.echo===undefined){throw new Test262Error("scope");}"# = some false := by kernel_rfl
theorem wrong_branch : checked r#"var sky={spot:"local",year:2};var read=Function.call(sky,"this.echo=\"open\";return this.spot;");var got=read();assert.sameValue(got,undefined);if(this.echo!=="closed"&&sky.echo===undefined){throw new Test262Error("scope");}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DynamicLookup.Wrong.wrong_missing
#print axioms JsProof.Test262.DynamicLookup.Wrong.captured
#print axioms JsProof.Test262.DynamicLookup.Wrong.receiver_wrong
#print axioms JsProof.Test262.DynamicLookup.Wrong.wrong_branch

end JsProof.Test262.DynamicLookup.Wrong
