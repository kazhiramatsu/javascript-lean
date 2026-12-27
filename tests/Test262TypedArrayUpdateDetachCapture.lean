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

theorem capture_old : checked r#"testWithTypedArrayConstructors(function(C){let a=new C(1);let original=Object.getOwnPropertyDescriptor(a,0);$DETACHBUFFER(a.buffer);assert.throws(TypeError,function(){Object.defineProperty(a,0,original);});},null,["passthrough"]);"# = some true := by kernel_rfl

theorem capture_missing : checked r#"testWithTypedArrayConstructors(function(C){let a=new C(1);let original=Object.getOwnPropertyDescriptor(a,0);$DETACHBUFFER(a.buffer);assert.sameValue(Reflect.defineProperty(a,0,original),true);},null,["passthrough"]);"# = some false := by kernel_rfl

theorem capture_read : checked r#"testWithBigIntTypedArrayConstructors(function(C){let a=new C([8n]);let original=Object.getOwnPropertyDescriptor(a,0);$DETACHBUFFER(a.buffer);assert.sameValue(Reflect.defineProperty(a,1,original),false);assert.sameValue(original.value,8n);},null,["passthrough"]);"# = some true := by kernel_rfl

theorem capture_stale : checked r#"testWithTypedArrayConstructors(function(C){let a=new C(1);let original=Object.getOwnPropertyDescriptor(a,0);$DETACHBUFFER(a.buffer);assert.sameValue(Reflect.defineProperty(a,1,original),false);assert.sameValue(original.value,undefined);},null,["passthrough"]);"# = some false := by kernel_rfl

theorem capture_global : checked r#"var old={value:7,enumerable:true,configurable:true,writable:true};testWithTypedArrayConstructors(function(C){let a=new C(40);$DETACHBUFFER(a.buffer);assert.sameValue(Reflect.defineProperty(a,0,old),false);},null,["passthrough"]);"# = some true := by kernel_rfl

theorem capture_wrong_return : checked r#"var old={value:7,enumerable:true,configurable:true,writable:true};testWithTypedArrayConstructors(function(C){let a=new C(1);$DETACHBUFFER(a.buffer);assert.sameValue(Reflect.defineProperty(a,0,old),true);},null,["passthrough"]);"# = some false := by kernel_rfl

theorem capture_literal : checked r#"testWithTypedArrayConstructors(function(C){let a=new C(1);$DETACHBUFFER(a.buffer);assert.sameValue(Reflect.defineProperty(a,0,{writable:true}),false);},null,["passthrough"]);"# = some true := by kernel_rfl

theorem capture_throws : checked r#"testWithTypedArrayConstructors(function(C){let a=new C(1);$DETACHBUFFER(a.buffer);assert.throws(TypeError,function(){Reflect.defineProperty(a,0,{});});},null,["passthrough"]);"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayUpdateDetach.Controls

#print axioms JsProof.Test262.TypedArrayUpdateDetach.Controls.capture_old
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Controls.capture_missing
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Controls.capture_read
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Controls.capture_stale
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Controls.capture_global
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Controls.capture_wrong_return
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Controls.capture_literal
#print axioms JsProof.Test262.TypedArrayUpdateDetach.Controls.capture_throws
