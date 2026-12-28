import Test262BoundNewTarget
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BoundNewTarget.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := SearchScripts.lexAll s | return false
  return (BoundNewTarget.parse ts).isSome

theorem excluded_shadow : admitted r#"var observed; function Ctor(){ observed = new.target; } var Reflect = Ctor.bind(); var Mid = Reflect.bind(); var End = Mid.bind(); var item = Reflect.construct(End, [], Reflect); assert.sameValue(observed, Ctor); assert.sameValue(Object.getPrototypeOf(item), Ctor.prototype);"# = false := by kernel_rfl
theorem excluded_name_collision : admitted r#"var observed; function Ctor(){ observed = new.target; } var Alias = Ctor.bind(); var Alias = Alias.bind(); var End = Alias.bind(); var item = Reflect.construct(End, [], Alias); assert.sameValue(observed, Ctor); assert.sameValue(Object.getPrototypeOf(item), Ctor.prototype);"# = false := by kernel_rfl
theorem excluded_skip : admitted r#"var observed; function Ctor(){ observed = new.target; } var Alias = Ctor.bind(); var Mid = Alias.bind(); var End = Ctor.bind(); var item = Reflect.construct(End, [], Alias); assert.sameValue(observed, Ctor); assert.sameValue(Object.getPrototypeOf(item), Ctor.prototype);"# = false := by kernel_rfl
theorem excluded_malformed : admitted r#"var observed; function Ctor(){ observed = new.this; } var Alias = Ctor.bind(); var Mid = Alias.bind(); var End = Mid.bind(); var item = Reflect.construct(End, [], Alias); assert.sameValue(observed, Ctor); assert.sameValue(Object.getPrototypeOf(item), Ctor.prototype);"# = false := by kernel_rfl
theorem excluded_unbound : admitted r#"var observed; function Ctor(){ observed = new.target; } var Alias = Ctor.bind(); var Mid = Alias.bind(); var End = Mid.bind(); var item = Reflect.construct(End, [], Unbound); assert.sameValue(observed, Ctor); assert.sameValue(Object.getPrototypeOf(item), Ctor.prototype);"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"var observed; function Ctor(){ observed = new.target; } var Alias = Ctor.bind(); var Mid = Alias.bind(); var End = Mid.bind(); var item = Reflect.construct(End, [], Alias); assert.sameValue(observed, Ctor); assert.sameValue(Object.getPrototypeOf(item), Ctor.prototype); item = 0;"# = false := by kernel_rfl
theorem excluded_accessor : admitted r#"var observed; function Ctor(){ observed = new.target; } var Alias = Ctor.bind(); var Mid = Alias.bind(); var End = Mid.bind(); var item = Reflect.construct(End, [item], Alias); assert.sameValue(observed, Ctor); assert.sameValue(Object.getPrototypeOf(item), Ctor.prototype);"# = false := by kernel_rfl

#print axioms JsProof.Test262.BoundNewTarget.Boundary.excluded_shadow
#print axioms JsProof.Test262.BoundNewTarget.Boundary.excluded_name_collision
#print axioms JsProof.Test262.BoundNewTarget.Boundary.excluded_skip
#print axioms JsProof.Test262.BoundNewTarget.Boundary.excluded_malformed
#print axioms JsProof.Test262.BoundNewTarget.Boundary.excluded_unbound
#print axioms JsProof.Test262.BoundNewTarget.Boundary.excluded_trailing
#print axioms JsProof.Test262.BoundNewTarget.Boundary.excluded_accessor
end JsProof.Test262.BoundNewTarget.Boundary
