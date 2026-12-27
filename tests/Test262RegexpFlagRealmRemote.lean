import Test262RegexpFlagRealm
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegexpFlagRealm.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem remote_cross : checked r#"var east=Object.getOwnPropertyDescriptor(RegExp.prototype,'unicodeSets').get;var g=$262.createRealm().global;var p=g.RegExp.prototype;var west=Object.getOwnPropertyDescriptor(p,'sticky').get;assert.throws(g.TypeError,function(){west.call(RegExp.prototype);});"# = some true := by kernel_rfl

theorem remote_self : checked r#"var east=Object.getOwnPropertyDescriptor(RegExp.prototype,'unicodeSets').get;var g=$262.createRealm().global;var p=g.RegExp.prototype;var west=Object.getOwnPropertyDescriptor(p,'sticky').get;assert.throws(g.TypeError,function(){west.call(p);});"# = some false := by kernel_rfl

theorem remote_wrong : checked r#"var east=Object.getOwnPropertyDescriptor(RegExp.prototype,'unicodeSets').get;var g=$262.createRealm().global;var p=g.RegExp.prototype;var west=Object.getOwnPropertyDescriptor(p,'sticky').get;assert.throws(TypeError,function(){west.call(RegExp.prototype);});"# = some false := by kernel_rfl

theorem remote_twice : checked r#"var east=Object.getOwnPropertyDescriptor(RegExp.prototype,'unicodeSets').get;var g=$262.createRealm().global;var p=g.RegExp.prototype;var west=Object.getOwnPropertyDescriptor(p,'sticky').get;assert.throws(g.TypeError,function(){west.call(RegExp.prototype);});assert.throws(g.TypeError,function(){west.call(RegExp.prototype);});"# = some true := by kernel_rfl

end JsProof.Test262.RegexpFlagRealm.Controls

#print axioms JsProof.Test262.RegexpFlagRealm.Controls.remote_cross
#print axioms JsProof.Test262.RegexpFlagRealm.Controls.remote_self
#print axioms JsProof.Test262.RegexpFlagRealm.Controls.remote_wrong
#print axioms JsProof.Test262.RegexpFlagRealm.Controls.remote_twice
