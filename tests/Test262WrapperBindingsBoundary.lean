import Test262WrapperBindings
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.WrapperBindings.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := WrapperBindings.lexAll s | return false
  return (WrapperBindings.parse ts).isSome

theorem excluded_shadow : admitted r#"var Number=new Boolean(0);assert.sameValue(Number.valueOf(),false);var Number=new Boolean(new Object());assert.sameValue(Number.valueOf(),true);"# = false := by kernel_rfl
theorem excluded_stale_name : admitted r#"var obj=new Number(41);assert.sameValue(entry.valueOf(),41);"# = false := by kernel_rfl
theorem excluded_foreign_proto : admitted r#"var flag=new Boolean(10);assert.sameValue(typeof flag.constructor.prototype,"object");var amount=new Number();assert(Number.prototype.isPrototypeOf(amount));var check=new Boolean();assert.sameValue(Number.prototype,check.constructor.prototype);"# = false := by kernel_rfl
theorem excluded_missing_read : admitted r#"var token=new Boolean(0);assert.sameValue(token.valueOf(),false);var token=new Boolean(new Object());assert.sameValue(token.valueOf(),true);var token=new Boolean(1);"# = false := by kernel_rfl
theorem excluded_object_coercion : admitted r#"var token=new Boolean(0);assert.sameValue(token.valueOf(),false);var token=new Number(new Object());assert.sameValue(token.valueOf(),true);"# = false := by kernel_rfl
theorem excluded_argument : admitted r#"var obj=new Number(41);assert.sameValue(obj.valueOf(1),41);"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"var obj=new Number(41);assert.sameValue(obj.valueOf(),41);assert(false);"# = false := by kernel_rfl
theorem excluded_empty : admitted r#""# = false := by kernel_rfl

#print axioms JsProof.Test262.WrapperBindings.Boundary.excluded_shadow
#print axioms JsProof.Test262.WrapperBindings.Boundary.excluded_stale_name
#print axioms JsProof.Test262.WrapperBindings.Boundary.excluded_foreign_proto
#print axioms JsProof.Test262.WrapperBindings.Boundary.excluded_missing_read
#print axioms JsProof.Test262.WrapperBindings.Boundary.excluded_object_coercion
#print axioms JsProof.Test262.WrapperBindings.Boundary.excluded_argument
#print axioms JsProof.Test262.WrapperBindings.Boundary.excluded_extra
#print axioms JsProof.Test262.WrapperBindings.Boundary.excluded_empty

end JsProof.Test262.WrapperBindings.Boundary
