import Test262RegexpFlagRealm
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegexpFlagRealm.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem not_callable : accepted "var east=Object.getOwnPropertyDescriptor(RegExp.prototype,'unicodeSets').get;var g=$262.createRealm().global;var p=g.RegExp.prototype;var west=Object.getOwnPropertyDescriptor(p,'sticky').get;assert.throws(TypeError,function(){p.call(p);});" = false := by kernel_rfl

theorem bad_constructor : accepted "var east=Object.getOwnPropertyDescriptor(RegExp.prototype,'unicodeSets').get;var g=$262.createRealm().global;var p=g.RegExp.prototype;var west=Object.getOwnPropertyDescriptor(p,'sticky').get;assert.throws(Error,function(){east.call(p);});" = false := by kernel_rfl

theorem global_shadow : accepted "var east=Object.getOwnPropertyDescriptor(RegExp.prototype,'unicodeSets').get;var east=$262.createRealm().global;var p=g.RegExp.prototype;var west=Object.getOwnPropertyDescriptor(p,'sticky').get;assert.throws(TypeError,function(){east.call(p);});" = false := by kernel_rfl

theorem foreign_alias : accepted "var east=Object.getOwnPropertyDescriptor(RegExp.prototype,'unicodeSets').get;var g=$262.createRealm().global;var p=RegExp.prototype;var west=Object.getOwnPropertyDescriptor(p,'sticky').get;assert.throws(g.TypeError,function(){west.call(RegExp.prototype);});" = false := by kernel_rfl

theorem same_alias : accepted "var east=Object.getOwnPropertyDescriptor(RegExp.prototype,'unicodeSets').get;var g=$262.createRealm().global;var p=g.RegExp.prototype;var east=Object.getOwnPropertyDescriptor(p,'sticky').get;assert.throws(g.TypeError,function(){east.call(RegExp.prototype);});" = false := by kernel_rfl

theorem generic : accepted "var east=Object.getOwnPropertyDescriptor(RegExp.prototype,'flags').get;var g=$262.createRealm().global;var p=g.RegExp.prototype;var west=Object.getOwnPropertyDescriptor(p,'sticky').get;assert.throws(TypeError,function(){east.call(p);});" = false := by kernel_rfl

theorem wrong_realm : accepted "var east=Object.getOwnPropertyDescriptor(RegExp.prototype,'unicodeSets').get;var g=$262.createRealm().global;var p=g.RegExp.prototype;var west=Object.getOwnPropertyDescriptor(p,'sticky').get;assert.throws(p.TypeError,function(){west.call(RegExp.prototype);});" = false := by kernel_rfl

theorem trailing : accepted "var east=Object.getOwnPropertyDescriptor(RegExp.prototype,'unicodeSets').get;var g=$262.createRealm().global;var p=g.RegExp.prototype;var west=Object.getOwnPropertyDescriptor(p,'sticky').get;assert.throws(TypeError,function(){east.call(p);});west.call(p);" = false := by kernel_rfl

theorem empty : accepted "var east=Object.getOwnPropertyDescriptor(RegExp.prototype,'unicodeSets').get;var g=$262.createRealm().global;var p=g.RegExp.prototype;var west=Object.getOwnPropertyDescriptor(p,'sticky').get;" = false := by kernel_rfl

theorem callback_effect : accepted "var east=Object.getOwnPropertyDescriptor(RegExp.prototype,'unicodeSets').get;var g=$262.createRealm().global;var p=g.RegExp.prototype;var west=Object.getOwnPropertyDescriptor(p,'sticky').get;assert.throws(g.TypeError,function(){g=undefined;west.call(RegExp.prototype);});" = false := by kernel_rfl

theorem other_global : accepted "var east=Object.getOwnPropertyDescriptor(RegExp.prototype,'unicodeSets').get;var g=other.createRealm().global;var p=g.RegExp.prototype;var west=Object.getOwnPropertyDescriptor(p,'sticky').get;assert.throws(TypeError,function(){east.call(p);});" = false := by kernel_rfl

end JsProof.Test262.RegexpFlagRealm.Boundary

#print axioms JsProof.Test262.RegexpFlagRealm.Boundary.not_callable
#print axioms JsProof.Test262.RegexpFlagRealm.Boundary.bad_constructor
#print axioms JsProof.Test262.RegexpFlagRealm.Boundary.global_shadow
#print axioms JsProof.Test262.RegexpFlagRealm.Boundary.foreign_alias
#print axioms JsProof.Test262.RegexpFlagRealm.Boundary.same_alias
#print axioms JsProof.Test262.RegexpFlagRealm.Boundary.generic
#print axioms JsProof.Test262.RegexpFlagRealm.Boundary.wrong_realm
#print axioms JsProof.Test262.RegexpFlagRealm.Boundary.trailing
#print axioms JsProof.Test262.RegexpFlagRealm.Boundary.empty
#print axioms JsProof.Test262.RegexpFlagRealm.Boundary.callback_effect
#print axioms JsProof.Test262.RegexpFlagRealm.Boundary.other_global
