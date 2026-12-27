import Test262Frame
import Test262Reflexivity

/-! These inputs parse but cannot be certified by this profile. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FrameScripts.Unsupported

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem host_property : checked r#"var a=[1].map(function(){return this.length;},this);assert.sameValue(a[0],undefined);"# = some false := by kernel_rfl

theorem host_tag : checked r#"var a=[1].map(function(){return Object.prototype.toString.call(this);},this);assert.sameValue(a[0],'[object Object]');"# = some false := by kernel_rfl

theorem host_prototype : checked r#"var a=[1].map(function(){return this instanceof Object;},this);assert.sameValue(a[0],true);"# = some false := by kernel_rfl

theorem prohibited_mutation : checked r#"var obj=Array.prototype;obj[0]=3;var a=[1].map(function(){return true;});assert.sameValue(a[0],true);"# = some false := by kernel_rfl

theorem proto_alias : checked r#"var obj=Object.prototype;obj.res=3;var a=[1].map(function(){return true;});assert.sameValue(a[0],true);"# = some false := by kernel_rfl

theorem eval_alias : checked r#"var obj=eval;obj.res=3;var a=[1].map(function(){return true;});assert.sameValue(a[0],true);"# = some false := by kernel_rfl

theorem this_symbol : checked r#"var a=[1].map(function(){return this;},Symbol());assert.notSameValue(a[0],undefined);"# = some false := by kernel_rfl

theorem this_bigint : checked r#"var a=[1].map(function(){return this;},23n);assert.notSameValue(a[0],undefined);"# = some false := by kernel_rfl

theorem imprecise_increment : checked r#"var called=9007199254740992;[1].forEach(function(){called++;});assert.sameValue(called,9007199254740992);"# = some false := by kernel_rfl

theorem inert_method : checked r#"var obj=new Date(0);var a=[1].map(function(){return this.valueOf();},obj);assert.sameValue(a[0],0);"# = some false := by kernel_rfl

theorem receiver_missing : checked r#"var a=Array.prototype.map.call(this,function(){return true;});assert.sameValue(a.length,0);"# = some false := by kernel_rfl

theorem missing_function : checked r#"var a=[4].map(callbackfn);assert.sameValue(a[0],4);"# = some false := by kernel_rfl

theorem nonarray_receiver : checked r#"var obj={};obj.length=1;obj[0]=4;var a=obj.map(function(v){return v;});assert.sameValue(a[0],4);"# = some false := by kernel_rfl

theorem empty_reduce : checked r#"var a=[].reduce(function(){return true;});assert.sameValue(a,undefined);"# = some false := by kernel_rfl

theorem name_collision : checked r#"function callbackfn(){} function callbackfn(){return true;}assert([1].every(callbackfn));"# = some false := by kernel_rfl

theorem missing_closure : checked r#"var f=new foo();assert([1].every(function(){return f;}));"# = some false := by kernel_rfl

theorem no_test : checked r#"[1].forEach(function(){});"# = some false := by kernel_rfl

theorem no_call : checked r#"assert.sameValue(1,1);"# = some false := by kernel_rfl

theorem array_object_length : checked r#"var arr=[];arr.length=new Number(4);assert(arr.every(function(){return true;}));"# = some false := by kernel_rfl

theorem stale_key : checked r#"var a=[1].map(function(obj){obj=8;return arguments[0];});assert.sameValue(a[0],8);"# = some false := by kernel_rfl

end JsProof.Test262.FrameScripts.Unsupported

#print axioms JsProof.Test262.FrameScripts.Unsupported.host_property
#print axioms JsProof.Test262.FrameScripts.Unsupported.host_tag
#print axioms JsProof.Test262.FrameScripts.Unsupported.host_prototype
#print axioms JsProof.Test262.FrameScripts.Unsupported.prohibited_mutation
#print axioms JsProof.Test262.FrameScripts.Unsupported.proto_alias
#print axioms JsProof.Test262.FrameScripts.Unsupported.eval_alias
#print axioms JsProof.Test262.FrameScripts.Unsupported.this_symbol
#print axioms JsProof.Test262.FrameScripts.Unsupported.this_bigint
#print axioms JsProof.Test262.FrameScripts.Unsupported.imprecise_increment
#print axioms JsProof.Test262.FrameScripts.Unsupported.inert_method
#print axioms JsProof.Test262.FrameScripts.Unsupported.receiver_missing
#print axioms JsProof.Test262.FrameScripts.Unsupported.missing_function
#print axioms JsProof.Test262.FrameScripts.Unsupported.nonarray_receiver
#print axioms JsProof.Test262.FrameScripts.Unsupported.empty_reduce
#print axioms JsProof.Test262.FrameScripts.Unsupported.name_collision
#print axioms JsProof.Test262.FrameScripts.Unsupported.missing_closure
#print axioms JsProof.Test262.FrameScripts.Unsupported.no_test
#print axioms JsProof.Test262.FrameScripts.Unsupported.no_call
#print axioms JsProof.Test262.FrameScripts.Unsupported.array_object_length
#print axioms JsProof.Test262.FrameScripts.Unsupported.stale_key
