import Test262ForwardFailure
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ForwardFailure.Realm

private def checked (s : String) : Option Bool := do
  let .ok ts := ForwardFailure.lexAll s | none
  let c ← ForwardFailure.parse ts
  return ForwardFailure.check true c

theorem foreign_member : checked r#"var child=$262.createRealm().global; var passArgs=child.Function.prototype.apply; assert.throws(child.TypeError,function(){passArgs.call(/entry/,{},[]);}); assert.throws(child.TypeError,function(){passArgs.call(undefined,{},[]);}); "# = some true := by kernel_rfl
theorem invalid_number : checked r#"var child=$262.createRealm().global; var runIt=new child.Function(); assert.throws(child.TypeError,function(){runIt.apply(null,21.5678);}); assert.throws(child.TypeError,function(){runIt.apply(null,Symbol("tag"));}); "# = some true := by kernel_rfl
theorem wrong_global : checked r#"var child=$262.createRealm().global; var passArgs=child.Function.prototype.apply; assert.throws(TypeError,function(){passArgs.call(3,{},[]);}); "# = some false := by kernel_rfl
theorem wrong_target : checked r#"var child=$262.createRealm().global; var runIt=new child.Function(); assert.throws(child.TypeError,function(){runIt.apply(null,undefined);}); "# = some false := by kernel_rfl
theorem wrong_caller : checked r#"var child=$262.createRealm().global; var passArgs=child.Function.prototype.apply; assert.throws(child.TypeError,function(){Reflect.apply([],1,[]);}); "# = some false := by kernel_rfl

#print axioms JsProof.Test262.ForwardFailure.Realm.foreign_member
#print axioms JsProof.Test262.ForwardFailure.Realm.invalid_number
#print axioms JsProof.Test262.ForwardFailure.Realm.wrong_global
#print axioms JsProof.Test262.ForwardFailure.Realm.wrong_target
#print axioms JsProof.Test262.ForwardFailure.Realm.wrong_caller

end JsProof.Test262.ForwardFailure.Realm
