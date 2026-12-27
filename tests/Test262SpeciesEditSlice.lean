import Test262SpeciesEdit
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SpeciesEdits.Slice

private def checked (cross : Bool) (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse cross ts with
    | some ss => some (check cross ss)
    | none => none
  | .error _ => none

theorem slice_negative_right : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var result=a.slice(1,-1);assert.sameValue(result.length,2);assert.sameValue(result[1],3);assert.sameValue(a[2],3);"# = some true := by kernel_rfl

theorem slice_negative_wrong : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var result=a.slice(1,-1);assert.sameValue(result.length,2);assert.sameValue(result[1],4);assert.sameValue(a[2],3);"# = some false := by kernel_rfl

theorem slice_open_right : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var result=a.slice(-2);assert.sameValue(result[0],3);assert.sameValue(result[1],4);"# = some true := by kernel_rfl

theorem slice_open_wrong : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var result=a.slice(-2);assert.sameValue(result[0],3);assert.sameValue(result[1],3);"# = some false := by kernel_rfl

theorem slice_reversed_right : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var result=a.slice(3,1);assert.sameValue(result.length,0);"# = some true := by kernel_rfl

theorem slice_reversed_wrong : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var result=a.slice(3,1);assert.sameValue(result.length,2);"# = some false := by kernel_rfl

theorem slice_undefined_right : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var result=a.slice(1,undefined);assert.sameValue(result.length,3);"# = some true := by kernel_rfl

theorem slice_undefined_wrong : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var result=a.slice(1,undefined);assert.sameValue(result.length,0);"# = some false := by kernel_rfl

theorem slice_length_right : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var result=a.slice(1,2);assert.sameValue(a.length,4);assert.sameValue(a[1],2);"# = some true := by kernel_rfl

theorem slice_length_wrong : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var result=a.slice(1,2);assert.sameValue(a.length,3);assert.sameValue(a[1],2);"# = some false := by kernel_rfl

theorem slice_zero_right : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var result=a.slice(0,-0);assert.sameValue(result.length,0);"# = some true := by kernel_rfl

theorem slice_zero_wrong : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var result=a.slice(0,-0);assert.sameValue(result.length,4);"# = some false := by kernel_rfl

theorem slice_intrinsic_right : checked false r#"var a=[3];a.constructor=undefined;var result=a.slice();assert(Array.isArray(result));assert.sameValue(result[0],3);"# = some true := by kernel_rfl

theorem slice_intrinsic_wrong : checked false r#"var a=[3];a.constructor=undefined;var result=a.slice();assert(Array.isArray(result));assert.sameValue(result[0],0);"# = some false := by kernel_rfl

theorem slice_null_right : checked false r#"var a=[3];a.constructor=null;assert.throws(TypeError,function(){a.slice();});"# = some true := by kernel_rfl

theorem slice_null_wrong : checked false r#"var a=[3];a.constructor=null;assert.throws(RangeError,function(){a.slice();});"# = some false := by kernel_rfl

theorem slice_proxied_constructor_right : checked false r#"var Maker=function(){};var proxy=new Proxy(new Proxy(Maker,{}),{});var a=[6,8];a.constructor={};a.constructor[Symbol.species]=proxy;var result=a.slice(0,1);assert.sameValue(Object.getPrototypeOf(result),Maker.prototype);"# = some true := by kernel_rfl

theorem slice_proxied_constructor_wrong : checked false r#"var Maker=function(){};var proxy=new Proxy(new Proxy(Maker,{}),{});var a=[6,8];a.constructor={};a.constructor[Symbol.species]=proxy;var result=a.slice(0,1);assert.sameValue(Object.getPrototypeOf(result),Array.prototype);"# = some false := by kernel_rfl

theorem slice_proxied_throw_right : checked false r#"var Maker=function(){throw new Test262Error();};var proxy=new Proxy(new Proxy(Maker,{}),{});var a=[6,8];a.constructor={};a.constructor[Symbol.species]=proxy;assert.throws(Test262Error,function(){a.slice(0,1);});"# = some true := by kernel_rfl

theorem slice_proxied_throw_wrong : checked false r#"var Maker=function(){throw new Test262Error();};var proxy=new Proxy(new Proxy(Maker,{}),{});var a=[6,8];a.constructor={};a.constructor[Symbol.species]=proxy;assert.throws(TypeError,function(){a.slice(0,1);});"# = some false := by kernel_rfl

theorem slice_proxy_array_right : checked false r#"var Maker=[];var proxy=new Proxy(new Proxy(Maker,{}),{});var a=[6,8];a.constructor={};a.constructor[Symbol.species]=proxy;assert.throws(TypeError,function(){a.slice(0,1);});"# = some true := by kernel_rfl

theorem slice_proxy_array_wrong : checked false r#"var Maker=[];var proxy=new Proxy(new Proxy(Maker,{}),{});var a=[6,8];a.constructor={};a.constructor[Symbol.species]=proxy;assert.throws(Test262Error,function(){a.slice(0,1);});"# = some false := by kernel_rfl

theorem slice_proxy_getter_right : checked false r#"var Maker=function(){};var calls=0;var proxy=new Proxy(new Proxy(Maker,{}),{});var a=[6,8];a.constructor={};Object.defineProperty(a.constructor,Symbol.species,{get:function(){calls+=1;}});var result=a.slice();assert.sameValue(calls,1);"# = some true := by kernel_rfl

theorem slice_proxy_getter_wrong : checked false r#"var Maker=function(){};var calls=0;var proxy=new Proxy(new Proxy(Maker,{}),{});var a=[6,8];a.constructor={};Object.defineProperty(a.constructor,Symbol.species,{get:function(){calls+=1;}});var result=a.slice();assert.sameValue(calls,0);"# = some false := by kernel_rfl

theorem slice_ctor_throw_right : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=function(n){throw new Test262Error();};assert.throws(Test262Error,function(){a.slice(0,2);});"# = some true := by kernel_rfl

theorem slice_ctor_throw_wrong : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=function(n){throw new Test262Error();};assert.throws(TypeError,function(){a.slice(0,2);});"# = some false := by kernel_rfl

theorem slice_getter_throw_right : checked false r#"var a=[5];Object.defineProperty(a,"constructor",{get:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){a.slice();});"# = some true := by kernel_rfl

theorem slice_getter_throw_wrong : checked false r#"var a=[5];Object.defineProperty(a,"constructor",{get:function(){throw new Test262Error();}});assert.throws(TypeError,function(){a.slice();});"# = some false := by kernel_rfl

theorem slice_species_throw_right : checked false r#"var a=[1,2,3,4];a.constructor={};Object.defineProperty(a.constructor,Symbol.species,{get:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){a.slice(0,2);});"# = some true := by kernel_rfl

theorem slice_species_throw_wrong : checked false r#"var a=[1,2,3,4];a.constructor={};Object.defineProperty(a.constructor,Symbol.species,{get:function(){throw new Test262Error();}});assert.throws(TypeError,function(){a.slice(0,2);});"# = some false := by kernel_rfl

theorem slice_closure_right : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=function(n){this.length=0;Object.preventExtensions(this);};assert.throws(TypeError,function(){a.slice(0,2);});assert.sameValue(a[0],1);assert.sameValue(a.length,4);"# = some true := by kernel_rfl

theorem slice_closure_wrong : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=function(n){this.length=0;Object.preventExtensions(this);};assert.throws(TypeError,function(){a.slice(0,2);});assert.sameValue(a[0],1);assert.sameValue(a.length,2);"# = some false := by kernel_rfl

theorem slice_writable_right : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=function(n){Object.defineProperty(this,"0",{writable:true,configurable:false});};assert.throws(TypeError,function(){a.slice(0,2);});assert.sameValue(a.length,4);assert.sameValue(a[1],2);"# = some true := by kernel_rfl

theorem slice_writable_wrong : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=function(n){Object.defineProperty(this,"0",{writable:true,configurable:false});};assert.throws(TypeError,function(){a.slice(0,2);});assert.sameValue(a.length,4);assert.sameValue(a[1],1);"# = some false := by kernel_rfl

theorem slice_accessor_right : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=function(n){Object.defineProperty(this,"0",{set:function(v){},configurable:false});};assert.throws(TypeError,function(){a.slice(0,2);});"# = some true := by kernel_rfl

theorem slice_accessor_wrong : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=function(n){Object.defineProperty(this,"0",{set:function(v){},configurable:false});};assert.throws(RangeError,function(){a.slice(0,2);});"# = some false := by kernel_rfl

theorem slice_count_right : checked false r#"var calls=0;var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=function(n){calls+=1;};var result=a.slice(0,2);assert.sameValue(calls,1);"# = some true := by kernel_rfl

theorem slice_count_wrong : checked false r#"var calls=0;var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=function(n){calls+=1;};var result=a.slice(0,2);assert.sameValue(calls,0);"# = some false := by kernel_rfl

theorem slice_revocation_right : checked false r#"var entry=Proxy.revocable([],{});var calls=0;Object.defineProperty(entry.proxy,"constructor",{get:function(){calls+=1;}});entry.revoke();assert.throws(TypeError,function(){Array.prototype.slice.call(entry.proxy);});assert.sameValue(calls,0);"# = some true := by kernel_rfl

theorem slice_revocation_wrong : checked false r#"var entry=Proxy.revocable([],{});var calls=0;Object.defineProperty(entry.proxy,"constructor",{get:function(){calls+=1;}});entry.revoke();assert.throws(TypeError,function(){Array.prototype.slice.call(entry.proxy);});assert.sameValue(calls,1);"# = some false := by kernel_rfl

theorem slice_proxy_right : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var forwarding=new Proxy(new Proxy(a,{}),{});var result=Array.prototype.slice.call(forwarding,0,1);assert.sameValue(result[0],1);"# = some true := by kernel_rfl

theorem slice_proxy_wrong : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var forwarding=new Proxy(new Proxy(a,{}),{});var result=Array.prototype.slice.call(forwarding,0,1);assert.sameValue(result[0],2);"# = some false := by kernel_rfl

theorem slice_array_intrinsic_right : checked true r#"var a=[1];var reads=0;var Other=$262.createRealm().global.Array;a.constructor=Other;Object.defineProperty(Other,Symbol.species,{get:function(){reads+=1;}});var result=a.slice();assert.sameValue(Object.getPrototypeOf(result),Array.prototype);assert.sameValue(reads,0);"# = some true := by kernel_rfl

theorem slice_array_intrinsic_wrong : checked true r#"var a=[1];var reads=0;var Other=$262.createRealm().global.Array;a.constructor=Other;Object.defineProperty(Other,Symbol.species,{get:function(){reads+=1;}});var result=a.slice();assert.sameValue(Object.getPrototypeOf(result),Array.prototype);assert.sameValue(reads,1);"# = some false := by kernel_rfl

theorem slice_foreign_object_right : checked true r#"var a=[1];var Other=$262.createRealm().global.Object;var Maker=function(){};a.constructor=Other;Other[Symbol.species]=Maker;var result=a.slice();assert.sameValue(Object.getPrototypeOf(result),Maker.prototype);"# = some true := by kernel_rfl

theorem slice_foreign_object_wrong : checked true r#"var a=[1];var Other=$262.createRealm().global.Object;var Maker=function(){};a.constructor=Other;Other[Symbol.species]=Maker;var result=a.slice();assert.sameValue(Object.getPrototypeOf(result),Array.prototype);"# = some false := by kernel_rfl

theorem slice_not_array_right : checked false r#"var a={length:0};var reads=0;Object.defineProperty(a,"constructor",{get:function(){reads+=1;}});var result=Array.prototype.slice.call(a);assert.sameValue(reads,0);"# = some true := by kernel_rfl

theorem slice_not_array_wrong : checked false r#"var a={length:0};var reads=0;Object.defineProperty(a,"constructor",{get:function(){reads+=1;}});var result=Array.prototype.slice.call(a);assert.sameValue(reads,1);"# = some false := by kernel_rfl

end JsProof.Test262.SpeciesEdits.Slice

#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_negative_right
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_negative_wrong
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_open_right
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_open_wrong
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_reversed_right
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_reversed_wrong
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_undefined_right
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_undefined_wrong
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_length_right
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_length_wrong
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_zero_right
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_zero_wrong
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_intrinsic_right
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_intrinsic_wrong
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_null_right
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_null_wrong
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_proxied_constructor_right
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_proxied_constructor_wrong
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_proxied_throw_right
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_proxied_throw_wrong
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_proxy_array_right
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_proxy_array_wrong
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_proxy_getter_right
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_proxy_getter_wrong
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_ctor_throw_right
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_ctor_throw_wrong
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_getter_throw_right
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_getter_throw_wrong
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_species_throw_right
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_species_throw_wrong
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_closure_right
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_closure_wrong
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_writable_right
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_writable_wrong
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_accessor_right
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_accessor_wrong
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_count_right
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_count_wrong
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_revocation_right
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_revocation_wrong
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_proxy_right
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_proxy_wrong
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_array_intrinsic_right
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_array_intrinsic_wrong
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_foreign_object_right
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_foreign_object_wrong
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_not_array_right
#print axioms JsProof.Test262.SpeciesEdits.Slice.slice_not_array_wrong
