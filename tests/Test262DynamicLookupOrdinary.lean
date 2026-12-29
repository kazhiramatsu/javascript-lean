import Test262DynamicLookup
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DynamicLookup.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DynamicLookup.lexAll s | none
  let c ← DynamicLookup.parse ts
  return DynamicLookup.check c

theorem delayed : checked r#"var see=Function.call("arbitrary","return future;");assert.sameValue(see(),undefined);var future="stored";assert.sameValue(see(),"stored");"# = some true := by kernel_rfl
theorem catch_missing : checked r#"var find=Function.call(this,"return absent;");try{find();throw new Test262Error("miss");}catch(failure){assert(failure instanceof ReferenceError);}this.absent=true;assert.sameValue(find(),true);"# = some true := by kernel_rfl
theorem writes : checked r#"var sky={spot:"local",year:2};var read=Function.call(sky,"this.echo=\"open\";return this.spot;");var got=read();assert.sameValue(got,undefined);if(this.echo!=="open"&&sky.echo===undefined){throw new Test262Error("scope");}"# = some true := by kernel_rfl
theorem reads_global : checked r#"var read=Function.call(null,"return this.stamp;");this.stamp=8;assert.sameValue(read(),8);"# = some true := by kernel_rfl
theorem replaced : checked r#"var f=Function.call(target,"return this.point;");var target={point:"x"};var f=Function.call(target,"return this.edge;");this.edge=5;assert.sameValue(f(),5);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DynamicLookup.Ordinary.delayed
#print axioms JsProof.Test262.DynamicLookup.Ordinary.catch_missing
#print axioms JsProof.Test262.DynamicLookup.Ordinary.writes
#print axioms JsProof.Test262.DynamicLookup.Ordinary.reads_global
#print axioms JsProof.Test262.DynamicLookup.Ordinary.replaced

end JsProof.Test262.DynamicLookup.Ordinary
