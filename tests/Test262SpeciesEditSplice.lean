import Test262SpeciesEdit
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SpeciesEdits.Splice

private def checked (cross : Bool) (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse cross ts with
    | some ss => some (check cross ss)
    | none => none
  | .error _ => none

theorem splice_ret_right : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var result=a.splice(1,2);assert.sameValue(result.length,2);assert.sameValue(result[0],2);assert.sameValue(result[1],3);"# = some true := by kernel_rfl

theorem splice_ret_wrong : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var result=a.splice(1,2);assert.sameValue(result.length,2);assert.sameValue(result[0],2);assert.sameValue(result[1],4);"# = some false := by kernel_rfl

theorem splice_shrink_right : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var result=a.splice(1,2);assert.sameValue(a.length,2);assert.sameValue(a[1],4);assert.sameValue(a[2],undefined);"# = some true := by kernel_rfl

theorem splice_shrink_wrong : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var result=a.splice(1,2);assert.sameValue(a.length,2);assert.sameValue(a[1],2);assert.sameValue(a[2],undefined);"# = some false := by kernel_rfl

theorem splice_grow_right : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var result=a.splice(1,1,9,8,7);assert.sameValue(a.length,6);assert.sameValue(a[1],9);assert.sameValue(a[2],8);assert.sameValue(a[3],7);assert.sameValue(a[4],3);assert.sameValue(a[5],4);"# = some true := by kernel_rfl

theorem splice_grow_wrong : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var result=a.splice(1,1,9,8,7);assert.sameValue(a.length,6);assert.sameValue(a[1],9);assert.sameValue(a[2],8);assert.sameValue(a[3],7);assert.sameValue(a[4],3);assert.sameValue(a[5],3);"# = some false := by kernel_rfl

theorem splice_present_right : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var result=a.splice(1,undefined);assert.sameValue(result.length,0);assert.sameValue(a.length,4);"# = some true := by kernel_rfl

theorem splice_present_wrong : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var result=a.splice(1,undefined);assert.sameValue(result.length,3);assert.sameValue(a.length,4);"# = some false := by kernel_rfl

theorem splice_absent_right : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var result=a.splice(1);assert.sameValue(result.length,3);assert.sameValue(a.length,1);"# = some true := by kernel_rfl

theorem splice_absent_wrong : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var result=a.splice(1);assert.sameValue(result.length,0);assert.sameValue(a.length,1);"# = some false := by kernel_rfl

theorem splice_no_args_right : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var result=a.splice();assert.sameValue(result.length,0);assert.sameValue(a.length,4);"# = some true := by kernel_rfl

theorem splice_no_args_wrong : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var result=a.splice();assert.sameValue(result.length,0);assert.sameValue(a.length,0);"# = some false := by kernel_rfl

theorem splice_replace_right : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var result=a.splice(-2,1,5);assert.sameValue(result[0],3);assert.sameValue(a[2],5);assert.sameValue(a.length,4);"# = some true := by kernel_rfl

theorem splice_replace_wrong : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var result=a.splice(-2,1,5);assert.sameValue(result[0],3);assert.sameValue(a[2],3);assert.sameValue(a.length,4);"# = some false := by kernel_rfl

theorem splice_alias_right : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var alias=a;var result=a.splice(0,2);assert.sameValue(alias.length,2);assert.sameValue(alias[0],3);"# = some true := by kernel_rfl

theorem splice_alias_wrong : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var alias=a;var result=a.splice(0,2);assert.sameValue(alias.length,2);assert.sameValue(alias[0],1);"# = some false := by kernel_rfl

theorem splice_proxied_constructor_right : checked false r#"var Maker=function(){};var proxy=new Proxy(new Proxy(Maker,{}),{});var a=[6,8];a.constructor={};a.constructor[Symbol.species]=proxy;var result=a.splice(0,1);assert.sameValue(Object.getPrototypeOf(result),Maker.prototype);"# = some true := by kernel_rfl

theorem splice_proxied_constructor_wrong : checked false r#"var Maker=function(){};var proxy=new Proxy(new Proxy(Maker,{}),{});var a=[6,8];a.constructor={};a.constructor[Symbol.species]=proxy;var result=a.splice(0,1);assert.sameValue(Object.getPrototypeOf(result),Array.prototype);"# = some false := by kernel_rfl

theorem splice_proxied_throw_right : checked false r#"var Maker=function(){throw new Test262Error();};var proxy=new Proxy(new Proxy(Maker,{}),{});var a=[6,8];a.constructor={};a.constructor[Symbol.species]=proxy;assert.throws(Test262Error,function(){a.splice(0,1);});"# = some true := by kernel_rfl

theorem splice_proxied_throw_wrong : checked false r#"var Maker=function(){throw new Test262Error();};var proxy=new Proxy(new Proxy(Maker,{}),{});var a=[6,8];a.constructor={};a.constructor[Symbol.species]=proxy;assert.throws(TypeError,function(){a.splice(0,1);});"# = some false := by kernel_rfl

theorem splice_proxy_array_right : checked false r#"var Maker=[];var proxy=new Proxy(new Proxy(Maker,{}),{});var a=[6,8];a.constructor={};a.constructor[Symbol.species]=proxy;assert.throws(TypeError,function(){a.splice(0,1);});"# = some true := by kernel_rfl

theorem splice_proxy_array_wrong : checked false r#"var Maker=[];var proxy=new Proxy(new Proxy(Maker,{}),{});var a=[6,8];a.constructor={};a.constructor[Symbol.species]=proxy;assert.throws(Test262Error,function(){a.splice(0,1);});"# = some false := by kernel_rfl

theorem splice_proxy_getter_right : checked false r#"var Maker=function(){};var calls=0;var proxy=new Proxy(new Proxy(Maker,{}),{});var a=[6,8];a.constructor={};Object.defineProperty(a.constructor,Symbol.species,{get:function(){calls+=1;}});var result=a.splice();assert.sameValue(calls,1);"# = some true := by kernel_rfl

theorem splice_proxy_getter_wrong : checked false r#"var Maker=function(){};var calls=0;var proxy=new Proxy(new Proxy(Maker,{}),{});var a=[6,8];a.constructor={};Object.defineProperty(a.constructor,Symbol.species,{get:function(){calls+=1;}});var result=a.splice();assert.sameValue(calls,0);"# = some false := by kernel_rfl

theorem splice_ctor_throw_right : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=function(n){throw new Test262Error();};assert.throws(Test262Error,function(){a.splice(0,2);});"# = some true := by kernel_rfl

theorem splice_ctor_throw_wrong : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=function(n){throw new Test262Error();};assert.throws(TypeError,function(){a.splice(0,2);});"# = some false := by kernel_rfl

theorem splice_getter_throw_right : checked false r#"var a=[5];Object.defineProperty(a,"constructor",{get:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){a.splice();});"# = some true := by kernel_rfl

theorem splice_getter_throw_wrong : checked false r#"var a=[5];Object.defineProperty(a,"constructor",{get:function(){throw new Test262Error();}});assert.throws(TypeError,function(){a.splice();});"# = some false := by kernel_rfl

theorem splice_species_throw_right : checked false r#"var a=[1,2,3,4];a.constructor={};Object.defineProperty(a.constructor,Symbol.species,{get:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){a.splice(0,2);});"# = some true := by kernel_rfl

theorem splice_species_throw_wrong : checked false r#"var a=[1,2,3,4];a.constructor={};Object.defineProperty(a.constructor,Symbol.species,{get:function(){throw new Test262Error();}});assert.throws(TypeError,function(){a.splice(0,2);});"# = some false := by kernel_rfl

theorem splice_closure_right : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=function(n){this.length=0;Object.preventExtensions(this);};assert.throws(TypeError,function(){a.splice(0,2);});assert.sameValue(a[0],1);assert.sameValue(a.length,4);"# = some true := by kernel_rfl

theorem splice_closure_wrong : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=function(n){this.length=0;Object.preventExtensions(this);};assert.throws(TypeError,function(){a.splice(0,2);});assert.sameValue(a[0],1);assert.sameValue(a.length,2);"# = some false := by kernel_rfl

theorem splice_writable_right : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=function(n){Object.defineProperty(this,"0",{writable:true,configurable:false});};assert.throws(TypeError,function(){a.splice(0,2);});assert.sameValue(a.length,4);assert.sameValue(a[1],2);"# = some true := by kernel_rfl

theorem splice_writable_wrong : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=function(n){Object.defineProperty(this,"0",{writable:true,configurable:false});};assert.throws(TypeError,function(){a.splice(0,2);});assert.sameValue(a.length,4);assert.sameValue(a[1],1);"# = some false := by kernel_rfl

theorem splice_accessor_right : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=function(n){Object.defineProperty(this,"0",{set:function(v){},configurable:false});};assert.throws(TypeError,function(){a.splice(0,2);});"# = some true := by kernel_rfl

theorem splice_accessor_wrong : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=function(n){Object.defineProperty(this,"0",{set:function(v){},configurable:false});};assert.throws(RangeError,function(){a.splice(0,2);});"# = some false := by kernel_rfl

theorem splice_count_right : checked false r#"var calls=0;var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=function(n){calls+=1;};var result=a.splice(0,2);assert.sameValue(calls,1);"# = some true := by kernel_rfl

theorem splice_count_wrong : checked false r#"var calls=0;var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=function(n){calls+=1;};var result=a.splice(0,2);assert.sameValue(calls,0);"# = some false := by kernel_rfl

theorem splice_revocation_right : checked false r#"var entry=Proxy.revocable([],{});var calls=0;Object.defineProperty(entry.proxy,"constructor",{get:function(){calls+=1;}});entry.revoke();assert.throws(TypeError,function(){Array.prototype.splice.call(entry.proxy);});assert.sameValue(calls,0);"# = some true := by kernel_rfl

theorem splice_revocation_wrong : checked false r#"var entry=Proxy.revocable([],{});var calls=0;Object.defineProperty(entry.proxy,"constructor",{get:function(){calls+=1;}});entry.revoke();assert.throws(TypeError,function(){Array.prototype.splice.call(entry.proxy);});assert.sameValue(calls,1);"# = some false := by kernel_rfl

theorem splice_proxy_right : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var forwarding=new Proxy(new Proxy(a,{}),{});var result=Array.prototype.splice.call(forwarding,0,1);assert.sameValue(result[0],1);"# = some true := by kernel_rfl

theorem splice_proxy_wrong : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var forwarding=new Proxy(new Proxy(a,{}),{});var result=Array.prototype.splice.call(forwarding,0,1);assert.sameValue(result[0],2);"# = some false := by kernel_rfl

theorem splice_array_intrinsic_right : checked true r#"var a=[1];var reads=0;var Other=$262.createRealm().global.Array;a.constructor=Other;Object.defineProperty(Other,Symbol.species,{get:function(){reads+=1;}});var result=a.splice();assert.sameValue(Object.getPrototypeOf(result),Array.prototype);assert.sameValue(reads,0);"# = some true := by kernel_rfl

theorem splice_array_intrinsic_wrong : checked true r#"var a=[1];var reads=0;var Other=$262.createRealm().global.Array;a.constructor=Other;Object.defineProperty(Other,Symbol.species,{get:function(){reads+=1;}});var result=a.splice();assert.sameValue(Object.getPrototypeOf(result),Array.prototype);assert.sameValue(reads,1);"# = some false := by kernel_rfl

theorem splice_foreign_object_right : checked true r#"var a=[1];var Other=$262.createRealm().global.Object;var Maker=function(){};a.constructor=Other;Other[Symbol.species]=Maker;var result=a.splice();assert.sameValue(Object.getPrototypeOf(result),Maker.prototype);"# = some true := by kernel_rfl

theorem splice_foreign_object_wrong : checked true r#"var a=[1];var Other=$262.createRealm().global.Object;var Maker=function(){};a.constructor=Other;Other[Symbol.species]=Maker;var result=a.splice();assert.sameValue(Object.getPrototypeOf(result),Array.prototype);"# = some false := by kernel_rfl

theorem splice_not_array_right : checked false r#"var a={length:0};var reads=0;Object.defineProperty(a,"constructor",{get:function(){reads+=1;}});var result=Array.prototype.splice.call(a);assert.sameValue(reads,0);"# = some true := by kernel_rfl

theorem splice_not_array_wrong : checked false r#"var a={length:0};var reads=0;Object.defineProperty(a,"constructor",{get:function(){reads+=1;}});var result=Array.prototype.splice.call(a);assert.sameValue(reads,1);"# = some false := by kernel_rfl

end JsProof.Test262.SpeciesEdits.Splice

#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_ret_right
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_ret_wrong
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_shrink_right
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_shrink_wrong
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_grow_right
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_grow_wrong
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_present_right
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_present_wrong
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_absent_right
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_absent_wrong
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_no_args_right
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_no_args_wrong
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_replace_right
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_replace_wrong
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_alias_right
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_alias_wrong
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_proxied_constructor_right
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_proxied_constructor_wrong
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_proxied_throw_right
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_proxied_throw_wrong
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_proxy_array_right
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_proxy_array_wrong
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_proxy_getter_right
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_proxy_getter_wrong
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_ctor_throw_right
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_ctor_throw_wrong
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_getter_throw_right
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_getter_throw_wrong
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_species_throw_right
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_species_throw_wrong
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_closure_right
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_closure_wrong
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_writable_right
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_writable_wrong
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_accessor_right
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_accessor_wrong
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_count_right
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_count_wrong
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_revocation_right
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_revocation_wrong
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_proxy_right
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_proxy_wrong
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_array_intrinsic_right
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_array_intrinsic_wrong
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_foreign_object_right
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_foreign_object_wrong
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_not_array_right
#print axioms JsProof.Test262.SpeciesEdits.Splice.splice_not_array_wrong
