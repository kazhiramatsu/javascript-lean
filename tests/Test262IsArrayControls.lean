import Test262IsArray
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.IsArrayScripts.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem array : checked r#"assert.sameValue(Array.isArray(Array(1)),true);"# = some true := by kernel_rfl

theorem prototype_array : checked r#"assert.sameValue(Array.isArray(Array.prototype),true);"# = some true := by kernel_rfl

theorem prototype_function : checked r#"assert.sameValue(Array.isArray(Function.prototype),false);"# = some true := by kernel_rfl

theorem arraylike : checked r#"assert.sameValue(Array.isArray({0:1,length:1}),false);"# = some true := by kernel_rfl

theorem fake_array : checked r#"assert.sameValue(Array.isArray({0:1,length:1}),true);"# = some false := by kernel_rfl

theorem boxed_number : checked r#"assert.sameValue(Array.isArray(new Number(0)),false);"# = some true := by kernel_rfl

theorem arguments : checked r#"var arg;(function fun(){arg=arguments;}(1,2));assert.sameValue(Array.isArray(arg),false);"# = some true := by kernel_rfl

theorem arguments_fail : checked r#"var arg;(function fun(){arg=arguments;}(1,2));assert.sameValue(Array.isArray(arg),true);"# = some false := by kernel_rfl

theorem child : checked r#"var proto=[1,2];var Con=function(){};Con.prototype=proto;var child=new Con();
assert.sameValue(Array.isArray(child),false);assert.sameValue(Array.isArray(proto),true);"# = some true := by kernel_rfl

theorem not_inherited : checked r#"var proto=Array.prototype;var Con=function(){};Con.prototype=proto;var child=new Con();
assert.sameValue(Array.isArray(child),true);"# = some false := by kernel_rfl

theorem function_alias : checked r#"var f=Array.isArray;assert.sameValue(typeof f,"function");assert.sameValue(Array.isArray(f),false);"# = some true := by kernel_rfl

theorem method_arity : checked r#"assert.sameValue(Array.isArray.length,1);"# = some true := by kernel_rfl

theorem wrong_arity : checked r#"assert.sameValue(Array.isArray.length,2);"# = some false := by kernel_rfl

theorem nested_proxy : checked r#"var source=new Proxy([],{});var outer=new Proxy(source,{});assert.sameValue(Array.isArray(outer),true);"# = some true := by kernel_rfl

theorem not_proxy_itself : checked r#"var source=new Proxy([],{});assert.sameValue(Array.isArray(source),false);"# = some false := by kernel_rfl

theorem no_get : checked r#"var source=new Proxy([],{get:function(){throw new Test262Error();}});assert.sameValue(Array.isArray(source),true);"# = some true := by kernel_rfl

theorem no_prototype_trap : checked r#"var source=new Proxy({},{getPrototypeOf:function(){throw new Test262Error();}});assert.sameValue(Array.isArray(source),false);"# = some true := by kernel_rfl

theorem no_keys_trap : checked r#"var source=new Proxy([],{ownKeys:function(){throw new Test262Error();}});assert.sameValue(Array.isArray(source),true);"# = some true := by kernel_rfl

theorem no_own_trap : checked r#"var source=new Proxy([],{getOwnPropertyDescriptor:function(){throw new Test262Error();}});assert.sameValue(Array.isArray(source),true);"# = some true := by kernel_rfl

theorem revoke_twice : checked r#"var handle=Proxy.revocable([],{});handle.revoke();handle.revoke();
assert.throws(TypeError,function(){Array.isArray(handle.proxy);});"# = some true := by kernel_rfl

theorem nested_revocation : checked r#"var handle=Proxy.revocable([],{});var outer=new Proxy(handle.proxy,{});
assert.sameValue(Array.isArray(outer),true);handle.revoke();
assert.throws(TypeError,function(){Array.isArray(outer);});"# = some true := by kernel_rfl

theorem revoked_ordinary : checked r#"var handle=Proxy.revocable({},{});assert.sameValue(Array.isArray(handle.proxy),false);
handle.revoke();assert.throws(TypeError,function(){Array.isArray(handle.proxy);});"# = some true := by kernel_rfl

theorem no_early_throw : checked r#"var handle=Proxy.revocable([],{});assert.throws(TypeError,function(){Array.isArray(handle.proxy);});"# = some false := by kernel_rfl

theorem no_unrelated_throw : checked r#"var source=[];var handle=Proxy.revocable(source,{});handle.revoke();
assert.throws(TypeError,function(){Array.isArray(handle.proxy);});assert.sameValue(Array.isArray(source),true);"# = some true := by kernel_rfl

end JsProof.Test262.IsArrayScripts.Controls

#print axioms JsProof.Test262.IsArrayScripts.Controls.array
#print axioms JsProof.Test262.IsArrayScripts.Controls.prototype_array
#print axioms JsProof.Test262.IsArrayScripts.Controls.prototype_function
#print axioms JsProof.Test262.IsArrayScripts.Controls.arraylike
#print axioms JsProof.Test262.IsArrayScripts.Controls.fake_array
#print axioms JsProof.Test262.IsArrayScripts.Controls.boxed_number
#print axioms JsProof.Test262.IsArrayScripts.Controls.arguments
#print axioms JsProof.Test262.IsArrayScripts.Controls.arguments_fail
#print axioms JsProof.Test262.IsArrayScripts.Controls.child
#print axioms JsProof.Test262.IsArrayScripts.Controls.not_inherited
#print axioms JsProof.Test262.IsArrayScripts.Controls.function_alias
#print axioms JsProof.Test262.IsArrayScripts.Controls.method_arity
#print axioms JsProof.Test262.IsArrayScripts.Controls.wrong_arity
#print axioms JsProof.Test262.IsArrayScripts.Controls.nested_proxy
#print axioms JsProof.Test262.IsArrayScripts.Controls.not_proxy_itself
#print axioms JsProof.Test262.IsArrayScripts.Controls.no_get
#print axioms JsProof.Test262.IsArrayScripts.Controls.no_prototype_trap
#print axioms JsProof.Test262.IsArrayScripts.Controls.no_keys_trap
#print axioms JsProof.Test262.IsArrayScripts.Controls.no_own_trap
#print axioms JsProof.Test262.IsArrayScripts.Controls.revoke_twice
#print axioms JsProof.Test262.IsArrayScripts.Controls.nested_revocation
#print axioms JsProof.Test262.IsArrayScripts.Controls.revoked_ordinary
#print axioms JsProof.Test262.IsArrayScripts.Controls.no_early_throw
#print axioms JsProof.Test262.IsArrayScripts.Controls.no_unrelated_throw
