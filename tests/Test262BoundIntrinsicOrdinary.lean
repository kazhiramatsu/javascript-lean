import Test262BoundIntrinsic
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BoundIntrinsic.Ordinary

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← BoundIntrinsic.parse ts
  return BoundIntrinsic.check m helper p

theorem bound_array : checked .both false r#"var wrap=Array.bind(null,2);var out=wrap();out.extra="ok";out[4]=9;assert.sameValue(out.length,5);assert.sameValue(out.extra,"ok");assert.sameValue(out[4],9);"# = some true := by kernel_rfl
theorem boxed_argument : checked .both false r#"var make=Object.bind(false,17);var box=make(6);assert((box==17),"wrong value");"# = some true := by kernel_rfl
theorem date_type : checked .both false r#"var bound=Date.bind("time");var text=bound(1,2,3);assert.sameValue(typeof(text),"string");"# = some true := by kernel_rfl
theorem first_boolean : checked .both false r#"var cb=Boolean.bind(1,"");var x=cb(true);assert.sameValue(x,false);"# = some true := by kernel_rfl
theorem string_render : checked .both false r#"var append=String.bind(false,12);var y=append(5);assert.sameValue(y,"12");"# = some true := by kernel_rfl
theorem numeric_text : checked .both false r#"var inc=Number.bind(null);var result=inc("13");assert.sameValue(result,13);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.BoundIntrinsic.Ordinary.bound_array
#print axioms JsProof.Test262.BoundIntrinsic.Ordinary.boxed_argument
#print axioms JsProof.Test262.BoundIntrinsic.Ordinary.date_type
#print axioms JsProof.Test262.BoundIntrinsic.Ordinary.first_boolean
#print axioms JsProof.Test262.BoundIntrinsic.Ordinary.string_render
#print axioms JsProof.Test262.BoundIntrinsic.Ordinary.numeric_text
end JsProof.Test262.BoundIntrinsic.Ordinary
