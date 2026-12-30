import Test262StringNumberSplitPower
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringNumberSplitPower.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringNumberSplitPower.lexAll s | none
  let c ← StringNumberSplitPower.parse ts
  return StringNumberSplitPower.check c

theorem limit : checked r#"var box=new Number(132); Number.prototype.split=String.prototype.split; var got=box.split(3,-Math.pow(2,32)+1); var ref=['132']; assert.sameValue(got.constructor,Array); assert.sameValue(got.length,ref.length); assert.sameValue(got[0],ref[0]);"# = some false := by kernel_rfl
theorem dropped_empty : checked r#"var box=new Number(2233); Number.prototype.split=String.prototype.split; var got=box.split(2,Math.pow(2,32)-1); var ref=['','33']; assert.sameValue(got.constructor,Array); assert.sameValue(got.length,ref.length); for(var k=0; k < ref.length; k++){assert.sameValue(got[k],ref[k]);}"# = some false := by kernel_rfl
theorem kept_digit : checked r#"var box=new Number(123); Number.prototype.split=String.prototype.split; var got=box.split(2,Math.pow(2,32)-1); var ref=['12','3']; assert.sameValue(got.constructor,Array); assert.sameValue(got.length,ref.length); for(var k=0; k < ref.length; k++){assert.sameValue(got[k],ref[k]);}"# = some false := by kernel_rfl
theorem kept_odd : checked r#"var box=new Number(9007199254740993); Number.prototype.split=String.prototype.split; var got=box.split(2,Math.pow(2,32)-1); var ref=['9007199','54740993']; assert.sameValue(got.constructor,Array); assert.sameValue(got.length,ref.length); for(var k=0; k < ref.length; k++){assert.sameValue(got[k],ref[k]);}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringNumberSplitPower.Wrong.limit
#print axioms JsProof.Test262.StringNumberSplitPower.Wrong.dropped_empty
#print axioms JsProof.Test262.StringNumberSplitPower.Wrong.kept_digit
#print axioms JsProof.Test262.StringNumberSplitPower.Wrong.kept_odd

end JsProof.Test262.StringNumberSplitPower.Wrong
