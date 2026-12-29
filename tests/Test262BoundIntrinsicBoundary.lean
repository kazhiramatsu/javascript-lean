import Test262BoundIntrinsic
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BoundIntrinsic.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := SearchScripts.lexAll s | return false
  return (BoundIntrinsic.parse ts).isSome

theorem excluded_rebound : admitted r#"var make=Object.bind(false,17);var box=Object(6);assert((box==17),"wrong value");"# = false := by kernel_rfl
theorem excluded_global_name : admitted r#"var Date=Date.bind("time");var text=Date(1,2,3);assert.sameValue(typeof(text),"string");"# = false := by kernel_rfl
theorem excluded_other_target : admitted r#"var wrap=Map.bind(null,2);var out=wrap();out.extra="ok";out[4]=9;assert.sameValue(out.length,5);assert.sameValue(out.extra,"ok");assert.sameValue(out[4],9);"# = false := by kernel_rfl
theorem excluded_operator_gap : admitted r#"var make=Object.bind(false,17);var box=make(6);assert((box= =17),"wrong value");"# = false := by kernel_rfl
theorem excluded_too_many : admitted r#"var make=Object.bind(false,17);var box=make(6);assert((box===17),"wrong value");"# = false := by kernel_rfl
theorem excluded_changed_binding : admitted r#"var bound=Date.bind("time");var text=bound(1,2,3);assert.sameValue(typeof(bound),"string");"# = false := by kernel_rfl
theorem excluded_effectful : admitted r#"var cb=Boolean.bind(1,"");var x=cb(work());assert.sameValue(x,false);"# = false := by kernel_rfl

#print axioms JsProof.Test262.BoundIntrinsic.Boundary.excluded_rebound
#print axioms JsProof.Test262.BoundIntrinsic.Boundary.excluded_global_name
#print axioms JsProof.Test262.BoundIntrinsic.Boundary.excluded_other_target
#print axioms JsProof.Test262.BoundIntrinsic.Boundary.excluded_operator_gap
#print axioms JsProof.Test262.BoundIntrinsic.Boundary.excluded_too_many
#print axioms JsProof.Test262.BoundIntrinsic.Boundary.excluded_changed_binding
#print axioms JsProof.Test262.BoundIntrinsic.Boundary.excluded_effectful
end JsProof.Test262.BoundIntrinsic.Boundary
