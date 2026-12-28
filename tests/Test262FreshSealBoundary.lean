import Test262FreshSeal
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FreshSeal.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := FreshSeal.lexAll s | return false
  return (FreshSeal.parse ts).isSome

theorem excluded_wrong_goal : admitted r#"Object.freeze(new WeakMap());"# = false := by kernel_rfl
theorem excluded_missing_new : admitted r#"Object.seal(Map());"# = false := by kernel_rfl
theorem excluded_nonempty_index : admitted r#"Object.seal(new Int8Array(1));"# = false := by kernel_rfl
theorem excluded_unbound : admitted r#"Object.seal(new UnknownClass());"# = false := by kernel_rfl
theorem excluded_bad_view : admitted r#"Object.seal(new DataView({}));"# = false := by kernel_rfl
theorem excluded_bad_callback : admitted r#"Object.seal(new Promise(() => { throw 1; }));"# = false := by kernel_rfl
theorem excluded_handler : admitted r#"Object.seal(new Proxy({}, {preventExtensions() {return false;}}));"# = false := by kernel_rfl
theorem excluded_bad_arrow : admitted r#"Object.seal(new FinalizationRegistry(() /*
*/ => {}));"# = false := by kernel_rfl
theorem excluded_bad_async : admitted r#"Object.seal(new (Object.getPrototypeOf(async
function(){}).constructor)());"# = false := by kernel_rfl
theorem excluded_tail : admitted r#"Object.seal(new SyntaxError()); 0;"# = false := by kernel_rfl

#print axioms JsProof.Test262.FreshSeal.Boundary.excluded_wrong_goal
#print axioms JsProof.Test262.FreshSeal.Boundary.excluded_missing_new
#print axioms JsProof.Test262.FreshSeal.Boundary.excluded_nonempty_index
#print axioms JsProof.Test262.FreshSeal.Boundary.excluded_unbound
#print axioms JsProof.Test262.FreshSeal.Boundary.excluded_bad_view
#print axioms JsProof.Test262.FreshSeal.Boundary.excluded_bad_callback
#print axioms JsProof.Test262.FreshSeal.Boundary.excluded_handler
#print axioms JsProof.Test262.FreshSeal.Boundary.excluded_bad_arrow
#print axioms JsProof.Test262.FreshSeal.Boundary.excluded_bad_async
#print axioms JsProof.Test262.FreshSeal.Boundary.excluded_tail

theorem no_host : check false (.compiled .asyncArrow) = false := by kernel_rfl
theorem outside_budget : check false (.dataView 4097) = false := by kernel_rfl

#print axioms JsProof.Test262.FreshSeal.Boundary.no_host
#print axioms JsProof.Test262.FreshSeal.Boundary.outside_budget

end JsProof.Test262.FreshSeal.Boundary
