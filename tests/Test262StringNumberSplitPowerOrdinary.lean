import Test262StringNumberSplitPower
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringNumberSplitPower.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringNumberSplitPower.lexAll s | none
  let c ← StringNumberSplitPower.parse ts
  return StringNumberSplitPower.check c

theorem one : checked r#"var box=new Number(2233); Number.prototype.split=String.prototype.split; var got=box.split(2,-Math.pow(2,32)+1); var ref=['']; assert.sameValue(got.constructor,Array); assert.sameValue(got.length,ref.length); assert.sameValue(got[0],ref[0]);"# = some true := by kernel_rfl
theorem adjacent : checked r#"var box=new Number(2233); Number.prototype.split=String.prototype.split; var got=box.split(2,Math.pow(2,32)-1); var ref=['','','33']; assert.sameValue(got.constructor,Array); assert.sameValue(got.length,ref.length); for(var k=0; k < ref.length; k++){assert.sameValue(got[k],ref[k]);}"# = some true := by kernel_rfl
theorem rounds_even : checked r#"var box=new Number(9007199254740993); Number.prototype.split=String.prototype.split; var got=box.split(2,Math.pow(2,32)-1); var ref=['9007199','5474099','']; assert.sameValue(got.constructor,Array); assert.sameValue(got.length,ref.length); for(var k=0; k < ref.length; k++){assert.sameValue(got[k],ref[k]);}"# = some true := by kernel_rfl
theorem missing : checked r#"var box=new Number(874); Number.prototype.split=String.prototype.split; var got=box.split(3,Math.pow(2,32)-1); var ref=['874']; assert.sameValue(got.constructor,Array); assert.sameValue(got.length,ref.length); for(var k=0; k < ref.length; k++){assert.sameValue(got[k],ref[k]);}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringNumberSplitPower.Ordinary.one
#print axioms JsProof.Test262.StringNumberSplitPower.Ordinary.adjacent
#print axioms JsProof.Test262.StringNumberSplitPower.Ordinary.rounds_even
#print axioms JsProof.Test262.StringNumberSplitPower.Ordinary.missing

end JsProof.Test262.StringNumberSplitPower.Ordinary
