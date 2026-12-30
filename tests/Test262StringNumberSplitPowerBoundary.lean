import Test262StringNumberSplitPower
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringNumberSplitPower.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringNumberSplitPower.lexAll s | return false
  return (StringNumberSplitPower.parse ts).isSome

theorem excluded_intrinsic : admitted r#"var Math=new Number(2233); Number.prototype.split=String.prototype.split; var got=Math.split(2,-Math.pow(2,32)+1); var ref=['']; assert.sameValue(got.constructor,Array); assert.sameValue(got.length,ref.length); assert.sameValue(got[0],ref[0]);"# = false := by kernel_rfl
theorem excluded_constructor : admitted r#"var box=Number(2233); Number.prototype.split=String.prototype.split; var got=box.split(2,-Math.pow(2,32)+1); var ref=['']; assert.sameValue(got.constructor,Array); assert.sameValue(got.length,ref.length); assert.sameValue(got[0],ref[0]);"# = false := by kernel_rfl
theorem excluded_prefix_pow : admitted r#"var box=new Number(2233); Number.prototype.split=String.prototype.split; var got=box.split(2,-(2**32)+1); var ref=['']; assert.sameValue(got.constructor,Array); assert.sameValue(got.length,ref.length); assert.sameValue(got[0],ref[0]);"# = false := by kernel_rfl
theorem excluded_other_exponent : admitted r#"var box=new Number(2233); Number.prototype.split=String.prototype.split; var got=box.split(2,-Math.pow(2,72)+1); var ref=['']; assert.sameValue(got.constructor,Array); assert.sameValue(got.length,ref.length); assert.sameValue(got[0],ref[0]);"# = false := by kernel_rfl
theorem excluded_unbound : admitted r#"var box=new Number(2233); Number.prototype.split=String.prototype.split; var got=box.split(2,Math.pow(2,32)-1); var ref=['','','33']; assert.sameValue(got.constructor,Array); assert.sameValue(got.length,ref.length); for(var k=0; k < ref.length; k++){assert.sameValue(got[c],ref[k]);}"# = false := by kernel_rfl
theorem excluded_wrong_guard : admitted r#"var box=new Number(2233); Number.prototype.split=String.prototype.split; var got=box.split(2,Math.pow(2,32)-1); var ref=['','','33']; assert.sameValue(got.constructor,Array); assert.sameValue(got.length,ref.length); for(var k=0; k <= ref.length; k++){assert.sameValue(got[k],ref[k]);}"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var box=new Number(2233); Number.prototype.split=String.prototype.split; var got=box.split(2,Math.pow(2,32)-1); var ref=['','','33']; assert.sameValue(got.constructor,Array); assert.sameValue(got.length,ref.length); for(var box=0; box < ref.length; box++){assert.sameValue(got[box],ref[box]);}"# = false := by kernel_rfl
theorem excluded_restricted : admitted r#"var box=new Number(2233); Number.prototype.split=String.prototype.split; var got=box.split(2,Math.pow(2,32)-1); var ref=['','','33']; assert.sameValue(got.constructor,Array); assert.sameValue(got.length,ref.length); for(var k=0; k < ref.length; k
++){assert.sameValue(got[k],ref[k]);}"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"var box=new Number(2233); Number.prototype.split=String.prototype.split; var got=box.split(2,Math.pow(2,32)-1); var ref=['','','33']; assert.sameValue(got.constructor,Array); assert.sameValue(got.length,ref.length); for(var k=0; k < ref.length; k++){assert.sameValue(got[k],ref[k]);}box=null;"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringNumberSplitPower.Boundary.excluded_intrinsic
#print axioms JsProof.Test262.StringNumberSplitPower.Boundary.excluded_constructor
#print axioms JsProof.Test262.StringNumberSplitPower.Boundary.excluded_prefix_pow
#print axioms JsProof.Test262.StringNumberSplitPower.Boundary.excluded_other_exponent
#print axioms JsProof.Test262.StringNumberSplitPower.Boundary.excluded_unbound
#print axioms JsProof.Test262.StringNumberSplitPower.Boundary.excluded_wrong_guard
#print axioms JsProof.Test262.StringNumberSplitPower.Boundary.excluded_shadow
#print axioms JsProof.Test262.StringNumberSplitPower.Boundary.excluded_restricted
#print axioms JsProof.Test262.StringNumberSplitPower.Boundary.excluded_trailing

end JsProof.Test262.StringNumberSplitPower.Boundary
