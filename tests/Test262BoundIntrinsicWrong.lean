import Test262BoundIntrinsic
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BoundIntrinsic.Wrong

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← BoundIntrinsic.parse ts
  return BoundIntrinsic.check m helper p

theorem wrong_length : checked .both false r#"var wrap=Array.bind(null,2);var out=wrap();out.extra="ok";out[4]=9;assert.sameValue(out.length,2);assert.sameValue(out.extra,"ok");assert.sameValue(out[4],9);"# = some false := by kernel_rfl
theorem boxed_receiver : checked .both false r#"var make=Object.bind(false,17);var box=make(6);assert((box==6),"wrong value");"# = some false := by kernel_rfl
theorem date_number : checked .both false r#"var bound=Date.bind("time");var text=bound(1,2,3);assert.sameValue(typeof(text),"number");"# = some false := by kernel_rfl
theorem wrong_boolean : checked .both false r#"var cb=Boolean.bind(1,"");var x=cb(true);assert.sameValue(x,true);"# = some false := by kernel_rfl
theorem string_second : checked .both false r#"var append=String.bind(false,12);var y=append(5);assert.sameValue(y,"5");"# = some false := by kernel_rfl

#print axioms JsProof.Test262.BoundIntrinsic.Wrong.wrong_length
#print axioms JsProof.Test262.BoundIntrinsic.Wrong.boxed_receiver
#print axioms JsProof.Test262.BoundIntrinsic.Wrong.date_number
#print axioms JsProof.Test262.BoundIntrinsic.Wrong.wrong_boolean
#print axioms JsProof.Test262.BoundIntrinsic.Wrong.string_second
end JsProof.Test262.BoundIntrinsic.Wrong
