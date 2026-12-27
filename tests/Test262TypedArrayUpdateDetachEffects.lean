import Test262TypedArrayUpdateDetach
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedArrayUpdateDetach.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem effects_coerce : checked r#"testWithTypedArrayConstructors(function(C){let a=new C(1);$DETACHBUFFER(a.buffer);let trap={valueOf(){throw new Test262Error();}};assert.throws(Test262Error,function(){a[0]=trap;});},null,["passthrough"]);"# = some true := by kernel_rfl

theorem effects_no_define : checked r#"testWithTypedArrayConstructors(function(C){let a=new C(1);$DETACHBUFFER(a.buffer);let trap={valueOf(){throw new Test262Error();}};assert.sameValue(Reflect.defineProperty(a,0,{value:trap}),false);},null,["passthrough"]);"# = some true := by kernel_rfl

theorem effects_order : checked r#"testWithTypedArrayConstructors(function(C){let a=new C(1);$DETACHBUFFER(a.buffer);let trap={valueOf(){throw new Test262Error();}};assert.throws(Test262Error,function(){Object.defineProperty(a,0,{value:trap});});},null,["passthrough"]);"# = some false := by kernel_rfl

theorem effects_define : checked r#"testWithTypedArrayConstructors(function(C){let a=new C(1);$DETACHBUFFER(a.buffer);let trap={valueOf(){throw new Test262Error();}};assert.throws(TypeError,function(){Object.defineProperty(a,0,{value:trap});});},null,["passthrough"]);"# = some true := by kernel_rfl

theorem effects_content : checked r#"testWithBigIntTypedArrayConstructors(function(C){let a=new C(1);$DETACHBUFFER(a.buffer);assert.throws(TypeError,function(){a[0]=3;});},null,["passthrough"]);"# = some true := by kernel_rfl

theorem effects_read : checked r#"testWithTypedArrayConstructors(function(C){let a=new C(1);$DETACHBUFFER(a.buffer);a[0]=37;assert.sameValue(a[0],37);},null,["passthrough"]);"# = some false := by kernel_rfl

theorem effects_own : checked r#"testWithTypedArrayConstructors(function(C){let a=new C(1);$DETACHBUFFER(a.buffer);assert.sameValue(Reflect.set(a,0,8),true);assert.sameValue(a.hasOwnProperty(0),false);},null,["passthrough"]);"# = some true := by kernel_rfl

theorem effects_own_wrong : checked r#"testWithTypedArrayConstructors(function(C){let a=new C(1);$DETACHBUFFER(a.buffer);assert.sameValue(Reflect.set(a,0,8),true);assert.sameValue(a.hasOwnProperty(0),true);},null,["passthrough"]);"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayUpdateDetach.Controls

#print axioms JsProof.Test262.TypedArrayUpdateDetach.Controls.effects_coerce
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Controls.effects_no_define
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Controls.effects_order
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Controls.effects_define
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Controls.effects_content
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Controls.effects_read
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Controls.effects_own
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Controls.effects_own_wrong
