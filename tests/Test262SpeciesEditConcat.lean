import Test262SpeciesEdit
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SpeciesEdits.Concat

private def checked (cross : Bool) (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse cross ts with
    | some ss => some (check cross ss)
    | none => none
  | .error _ => none

theorem concat_order_right : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var result=a.concat([5,6],7);assert.sameValue(result.length,7);assert.sameValue(result[4],5);assert.sameValue(result[5],6);assert.sameValue(result[6],7);"# = some true := by kernel_rfl

theorem concat_order_wrong : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var result=a.concat([5,6],7);assert.sameValue(result.length,7);assert.sameValue(result[4],5);assert.sameValue(result[5],6);assert.sameValue(result[6],6);"# = some false := by kernel_rfl

theorem concat_empty_right : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var result=a.concat([],[],5,[]);assert.sameValue(a.length,4);assert.sameValue(result.length,5);"# = some true := by kernel_rfl

theorem concat_empty_wrong : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var result=a.concat([],[],5,[]);assert.sameValue(a.length,4);assert.sameValue(result.length,8);"# = some false := by kernel_rfl

theorem concat_duplicate_right : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var result=a.concat(a);assert.sameValue(result[4],1);assert.sameValue(result[7],4);"# = some true := by kernel_rfl

theorem concat_duplicate_wrong : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var result=a.concat(a);assert.sameValue(result[4],1);assert.sameValue(result[7],1);"# = some false := by kernel_rfl

theorem concat_signed_right : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var result=a.concat(-0);assert.sameValue(result[4],-0);"# = some true := by kernel_rfl

theorem concat_signed_wrong : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var result=a.concat(-0);assert.sameValue(result[4],0);"# = some false := by kernel_rfl

theorem concat_repeated_right : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var o=a.concat([5]);var result=o.concat(6);assert.sameValue(o.length,5);assert.sameValue(result[5],6);"# = some true := by kernel_rfl

theorem concat_repeated_wrong : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var o=a.concat([5]);var result=o.concat(6);assert.sameValue(o.length,5);assert.sameValue(result[5],5);"# = some false := by kernel_rfl

theorem concat_number_right : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var result=a.concat(7,8);assert.sameValue(result.length,6);assert.sameValue(result[5],8);"# = some true := by kernel_rfl

theorem concat_number_wrong : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var result=a.concat(7,8);assert.sameValue(result.length,6);assert.sameValue(result[5],7);"# = some false := by kernel_rfl

theorem concat_array_right : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var result=a.concat([7,8]);assert.sameValue(result.length,6);assert.sameValue(result[5],8);"# = some true := by kernel_rfl

theorem concat_array_wrong : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var result=a.concat([7,8]);assert.sameValue(result.length,6);assert.sameValue(result[5],7);"# = some false := by kernel_rfl

theorem concat_unspread_right : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var other={};var result=a.concat(other);assert.sameValue(result.length,5);"# = some true := by kernel_rfl

theorem concat_unspread_wrong : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var other={};var result=a.concat(other);assert.sameValue(result.length,6);"# = some false := by kernel_rfl

theorem concat_proxied_constructor_right : checked false r#"var Maker=function(){};var proxy=new Proxy(new Proxy(Maker,{}),{});var a=[6,8];a.constructor={};a.constructor[Symbol.species]=proxy;var result=a.concat(0,1);assert.sameValue(Object.getPrototypeOf(result),Maker.prototype);"# = some true := by kernel_rfl

theorem concat_proxied_constructor_wrong : checked false r#"var Maker=function(){};var proxy=new Proxy(new Proxy(Maker,{}),{});var a=[6,8];a.constructor={};a.constructor[Symbol.species]=proxy;var result=a.concat(0,1);assert.sameValue(Object.getPrototypeOf(result),Array.prototype);"# = some false := by kernel_rfl

theorem concat_proxied_throw_right : checked false r#"var Maker=function(){throw new Test262Error();};var proxy=new Proxy(new Proxy(Maker,{}),{});var a=[6,8];a.constructor={};a.constructor[Symbol.species]=proxy;assert.throws(Test262Error,function(){a.concat(0,1);});"# = some true := by kernel_rfl

theorem concat_proxied_throw_wrong : checked false r#"var Maker=function(){throw new Test262Error();};var proxy=new Proxy(new Proxy(Maker,{}),{});var a=[6,8];a.constructor={};a.constructor[Symbol.species]=proxy;assert.throws(TypeError,function(){a.concat(0,1);});"# = some false := by kernel_rfl

theorem concat_proxy_array_right : checked false r#"var Maker=[];var proxy=new Proxy(new Proxy(Maker,{}),{});var a=[6,8];a.constructor={};a.constructor[Symbol.species]=proxy;assert.throws(TypeError,function(){a.concat(0,1);});"# = some true := by kernel_rfl

theorem concat_proxy_array_wrong : checked false r#"var Maker=[];var proxy=new Proxy(new Proxy(Maker,{}),{});var a=[6,8];a.constructor={};a.constructor[Symbol.species]=proxy;assert.throws(Test262Error,function(){a.concat(0,1);});"# = some false := by kernel_rfl

theorem concat_proxy_getter_right : checked false r#"var Maker=function(){};var calls=0;var proxy=new Proxy(new Proxy(Maker,{}),{});var a=[6,8];a.constructor={};Object.defineProperty(a.constructor,Symbol.species,{get:function(){calls+=1;}});var result=a.concat();assert.sameValue(calls,1);"# = some true := by kernel_rfl

theorem concat_proxy_getter_wrong : checked false r#"var Maker=function(){};var calls=0;var proxy=new Proxy(new Proxy(Maker,{}),{});var a=[6,8];a.constructor={};Object.defineProperty(a.constructor,Symbol.species,{get:function(){calls+=1;}});var result=a.concat();assert.sameValue(calls,0);"# = some false := by kernel_rfl

theorem concat_ctor_throw_right : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=function(n){throw new Test262Error();};assert.throws(Test262Error,function(){a.concat(0,2);});"# = some true := by kernel_rfl

theorem concat_ctor_throw_wrong : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=function(n){throw new Test262Error();};assert.throws(TypeError,function(){a.concat(0,2);});"# = some false := by kernel_rfl

theorem concat_getter_throw_right : checked false r#"var a=[5];Object.defineProperty(a,"constructor",{get:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){a.concat();});"# = some true := by kernel_rfl

theorem concat_getter_throw_wrong : checked false r#"var a=[5];Object.defineProperty(a,"constructor",{get:function(){throw new Test262Error();}});assert.throws(TypeError,function(){a.concat();});"# = some false := by kernel_rfl

theorem concat_species_throw_right : checked false r#"var a=[1,2,3,4];a.constructor={};Object.defineProperty(a.constructor,Symbol.species,{get:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){a.concat(0,2);});"# = some true := by kernel_rfl

theorem concat_species_throw_wrong : checked false r#"var a=[1,2,3,4];a.constructor={};Object.defineProperty(a.constructor,Symbol.species,{get:function(){throw new Test262Error();}});assert.throws(TypeError,function(){a.concat(0,2);});"# = some false := by kernel_rfl

theorem concat_closure_right : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=function(n){this.length=0;Object.preventExtensions(this);};assert.throws(TypeError,function(){a.concat(0,2);});assert.sameValue(a[0],1);assert.sameValue(a.length,4);"# = some true := by kernel_rfl

theorem concat_closure_wrong : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=function(n){this.length=0;Object.preventExtensions(this);};assert.throws(TypeError,function(){a.concat(0,2);});assert.sameValue(a[0],1);assert.sameValue(a.length,2);"# = some false := by kernel_rfl

theorem concat_writable_right : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=function(n){Object.defineProperty(this,"0",{writable:true,configurable:false});};assert.throws(TypeError,function(){a.concat(0,2);});assert.sameValue(a.length,4);assert.sameValue(a[1],2);"# = some true := by kernel_rfl

theorem concat_writable_wrong : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=function(n){Object.defineProperty(this,"0",{writable:true,configurable:false});};assert.throws(TypeError,function(){a.concat(0,2);});assert.sameValue(a.length,4);assert.sameValue(a[1],1);"# = some false := by kernel_rfl

theorem concat_accessor_right : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=function(n){Object.defineProperty(this,"0",{set:function(v){},configurable:false});};assert.throws(TypeError,function(){a.concat(0,2);});"# = some true := by kernel_rfl

theorem concat_accessor_wrong : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=function(n){Object.defineProperty(this,"0",{set:function(v){},configurable:false});};assert.throws(RangeError,function(){a.concat(0,2);});"# = some false := by kernel_rfl

theorem concat_count_right : checked false r#"var calls=0;var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=function(n){calls+=1;};var result=a.concat(0,2);assert.sameValue(calls,1);"# = some true := by kernel_rfl

theorem concat_count_wrong : checked false r#"var calls=0;var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=function(n){calls+=1;};var result=a.concat(0,2);assert.sameValue(calls,0);"# = some false := by kernel_rfl

theorem concat_revocation_right : checked false r#"var entry=Proxy.revocable([],{});var calls=0;Object.defineProperty(entry.proxy,"constructor",{get:function(){calls+=1;}});entry.revoke();assert.throws(TypeError,function(){Array.prototype.concat.call(entry.proxy);});assert.sameValue(calls,0);"# = some true := by kernel_rfl

theorem concat_revocation_wrong : checked false r#"var entry=Proxy.revocable([],{});var calls=0;Object.defineProperty(entry.proxy,"constructor",{get:function(){calls+=1;}});entry.revoke();assert.throws(TypeError,function(){Array.prototype.concat.call(entry.proxy);});assert.sameValue(calls,1);"# = some false := by kernel_rfl

theorem concat_proxy_right : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var forwarding=new Proxy(new Proxy(a,{}),{});var result=Array.prototype.concat.call(forwarding,0,1);assert.sameValue(result[0],1);"# = some true := by kernel_rfl

theorem concat_proxy_wrong : checked false r#"var a=[1,2,3,4];a.constructor={};a.constructor[Symbol.species]=null;var forwarding=new Proxy(new Proxy(a,{}),{});var result=Array.prototype.concat.call(forwarding,0,1);assert.sameValue(result[0],2);"# = some false := by kernel_rfl

theorem concat_array_intrinsic_right : checked true r#"var a=[1];var reads=0;var Other=$262.createRealm().global.Array;a.constructor=Other;Object.defineProperty(Other,Symbol.species,{get:function(){reads+=1;}});var result=a.concat();assert.sameValue(Object.getPrototypeOf(result),Array.prototype);assert.sameValue(reads,0);"# = some true := by kernel_rfl

theorem concat_array_intrinsic_wrong : checked true r#"var a=[1];var reads=0;var Other=$262.createRealm().global.Array;a.constructor=Other;Object.defineProperty(Other,Symbol.species,{get:function(){reads+=1;}});var result=a.concat();assert.sameValue(Object.getPrototypeOf(result),Array.prototype);assert.sameValue(reads,1);"# = some false := by kernel_rfl

theorem concat_foreign_object_right : checked true r#"var a=[1];var Other=$262.createRealm().global.Object;var Maker=function(){};a.constructor=Other;Other[Symbol.species]=Maker;var result=a.concat();assert.sameValue(Object.getPrototypeOf(result),Maker.prototype);"# = some true := by kernel_rfl

theorem concat_foreign_object_wrong : checked true r#"var a=[1];var Other=$262.createRealm().global.Object;var Maker=function(){};a.constructor=Other;Other[Symbol.species]=Maker;var result=a.concat();assert.sameValue(Object.getPrototypeOf(result),Array.prototype);"# = some false := by kernel_rfl

theorem concat_not_array_right : checked false r#"var a={length:0};var reads=0;Object.defineProperty(a,"constructor",{get:function(){reads+=1;}});var result=Array.prototype.concat.call(a);assert.sameValue(reads,0);"# = some true := by kernel_rfl

theorem concat_not_array_wrong : checked false r#"var a={length:0};var reads=0;Object.defineProperty(a,"constructor",{get:function(){reads+=1;}});var result=Array.prototype.concat.call(a);assert.sameValue(reads,1);"# = some false := by kernel_rfl

end JsProof.Test262.SpeciesEdits.Concat

#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_order_right
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_order_wrong
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_empty_right
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_empty_wrong
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_duplicate_right
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_duplicate_wrong
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_signed_right
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_signed_wrong
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_repeated_right
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_repeated_wrong
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_number_right
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_number_wrong
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_array_right
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_array_wrong
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_unspread_right
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_unspread_wrong
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_proxied_constructor_right
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_proxied_constructor_wrong
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_proxied_throw_right
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_proxied_throw_wrong
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_proxy_array_right
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_proxy_array_wrong
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_proxy_getter_right
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_proxy_getter_wrong
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_ctor_throw_right
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_ctor_throw_wrong
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_getter_throw_right
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_getter_throw_wrong
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_species_throw_right
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_species_throw_wrong
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_closure_right
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_closure_wrong
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_writable_right
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_writable_wrong
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_accessor_right
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_accessor_wrong
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_count_right
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_count_wrong
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_revocation_right
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_revocation_wrong
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_proxy_right
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_proxy_wrong
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_array_intrinsic_right
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_array_intrinsic_wrong
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_foreign_object_right
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_foreign_object_wrong
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_not_array_right
#print axioms JsProof.Test262.SpeciesEdits.Concat.concat_not_array_wrong
