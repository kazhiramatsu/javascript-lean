import Test262BoundNewTarget
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BoundNewTarget.Ordinary

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← BoundNewTarget.parse ts
  return BoundNewTarget.check m helper p

theorem outer_new : checked .both false r#"var observed; function Ctor(){ observed = new.target; } var Alias = Ctor.bind(); var Mid = Alias.bind(); var End = Mid.bind(); var item = new End(); assert.sameValue(observed, Ctor); assert.sameValue(Object.getPrototypeOf(item), Ctor.prototype);"# = some true := by kernel_rfl
theorem default_target : checked .both false r#"var observed; function Ctor(){ observed = new.target; } var Alias = Ctor.bind(); var item = Reflect.construct(Alias, []); assert.sameValue(observed, Ctor); assert.sameValue(Object.getPrototypeOf(item), Ctor.prototype);"# = some true := by kernel_rfl
theorem redirect_inner : checked .both false r#"var observed; function Ctor(){ observed = new.target; } var Alias = Ctor.bind(); var Mid = Alias.bind(); var End = Mid.bind(); var item = Reflect.construct(End, [], Alias); assert.sameValue(observed, Ctor); assert.sameValue(Object.getPrototypeOf(item), Ctor.prototype);"# = some true := by kernel_rfl
theorem outside : checked .both false r#"var observed; function Ctor(){ observed = new.target; } var Alias = Ctor.bind(); var Mid = Alias.bind(); var End = Mid.bind(); var item = Reflect.construct(Mid, [], End); assert.sameValue(observed, End); assert.sameValue(Object.getPrototypeOf(item), Object.prototype);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.BoundNewTarget.Ordinary.outer_new
#print axioms JsProof.Test262.BoundNewTarget.Ordinary.default_target
#print axioms JsProof.Test262.BoundNewTarget.Ordinary.redirect_inner
#print axioms JsProof.Test262.BoundNewTarget.Ordinary.outside
end JsProof.Test262.BoundNewTarget.Ordinary
