import Test262BoundNewTarget
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BoundNewTarget.Wrong

private def checked (m : DescriptorScripts.Modes) (helper : Bool) (s : String) : Option Bool := do
  let .ok ts := SearchScripts.lexAll s | none
  let p ← BoundNewTarget.parse ts
  return BoundNewTarget.check m helper p

theorem leaked_wrapper : checked .both false r#"var observed; function Ctor(){ observed = new.target; } var Alias = Ctor.bind(); var Mid = Alias.bind(); var End = Mid.bind(); var item = Reflect.construct(End, [], Mid); assert.sameValue(observed, Mid); assert.sameValue(Object.getPrototypeOf(item), Ctor.prototype);"# = some false := by kernel_rfl
theorem lost_foreign : checked .both false r#"var observed; function Ctor(){ observed = new.target; } var Alias = Ctor.bind(); var Mid = Alias.bind(); var End = Mid.bind(); var item = Reflect.construct(Alias, [], End); assert.sameValue(observed, Ctor); assert.sameValue(Object.getPrototypeOf(item), Object.prototype);"# = some false := by kernel_rfl
theorem bad_proto : checked .both false r#"var observed; function Ctor(){ observed = new.target; } var Alias = Ctor.bind(); var Mid = Alias.bind(); var End = Mid.bind(); var item = new End(); assert.sameValue(observed, Ctor); assert.sameValue(Object.getPrototypeOf(item), Object.prototype);"# = some false := by kernel_rfl
theorem foreign_proto : checked .both false r#"var observed; function Ctor(){ observed = new.target; } var Alias = Ctor.bind(); var Mid = Alias.bind(); var End = Mid.bind(); var item = Reflect.construct(Alias, [], End); assert.sameValue(observed, End); assert.sameValue(Object.getPrototypeOf(item), Ctor.prototype);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.BoundNewTarget.Wrong.leaked_wrapper
#print axioms JsProof.Test262.BoundNewTarget.Wrong.lost_foreign
#print axioms JsProof.Test262.BoundNewTarget.Wrong.bad_proto
#print axioms JsProof.Test262.BoundNewTarget.Wrong.foreign_proto
end JsProof.Test262.BoundNewTarget.Wrong
