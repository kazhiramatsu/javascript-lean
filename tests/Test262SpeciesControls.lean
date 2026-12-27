import Test262Species
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SpeciesScripts.Controls

private def checked (cross : Bool) (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse cross ts with
    | some ss => some (check cross ss)
    | none => none
  | .error _ => none

theorem constructor_error_right : checked false r#"var source=[9];var calls=0;var fn=function(){calls+=1;};Object.defineProperty(source,"constructor",{get:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){source.map(fn);});"# = some true := by kernel_rfl

theorem constructor_error_wrong : checked false r#"var source=[9];var calls=0;var fn=function(){calls+=1;};Object.defineProperty(source,"constructor",{get:function(){throw new Test262Error();}});assert.throws(TypeError,function(){source.map(fn);});"# = some false := by kernel_rfl

theorem constructor_before_call_right : checked false r#"var source=[9];var calls=0;var fn=function(){calls+=1;};Object.defineProperty(source,"constructor",{get:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){source.filter(fn);});assert.sameValue(calls,0);"# = some true := by kernel_rfl

theorem constructor_before_call_wrong : checked false r#"var source=[9];var calls=0;var fn=function(){calls+=1;};Object.defineProperty(source,"constructor",{get:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){source.filter(fn);});assert.sameValue(calls,1);"# = some false := by kernel_rfl

theorem species_error_right : checked false r#"var source=[9];var calls=0;var fn=function(){calls+=1;};source.constructor={};Object.defineProperty(source.constructor,Symbol.species,{get:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){source.filter(fn);});"# = some true := by kernel_rfl

theorem species_error_wrong : checked false r#"var source=[9];var calls=0;var fn=function(){calls+=1;};source.constructor={};Object.defineProperty(source.constructor,Symbol.species,{get:function(){throw new Test262Error();}});assert.throws(TypeError,function(){source.filter(fn);});"# = some false := by kernel_rfl

theorem non_array_lookup_right : checked false r#"var obj={length:0};var visits=0;Object.defineProperty(obj,"constructor",{get:function(){visits+=1;}});var result=Array.prototype.map.call(obj,function(){});assert(Array.isArray(result));assert.sameValue(visits,0);"# = some true := by kernel_rfl

theorem non_array_lookup_wrong : checked false r#"var obj={length:0};var visits=0;Object.defineProperty(obj,"constructor",{get:function(){visits+=1;}});var result=Array.prototype.map.call(obj,function(){});assert(Array.isArray(result));assert.sameValue(visits,1);"# = some false := by kernel_rfl

theorem non_array_length_right : checked false r#"var obj={length:0};var visits=0;Object.defineProperty(obj,"constructor",{get:function(){visits+=1;}});var result=Array.prototype.map.call(obj,function(){});assert(Array.isArray(result));assert.sameValue(result.length,0);"# = some true := by kernel_rfl

theorem non_array_length_wrong : checked false r#"var obj={length:0};var visits=0;Object.defineProperty(obj,"constructor",{get:function(){visits+=1;}});var result=Array.prototype.map.call(obj,function(){});assert(Array.isArray(result));assert.sameValue(result.length,1);"# = some false := by kernel_rfl

theorem arraylike_range_right : checked false r#"var receiver={length:4294967296};receiver.constructor=null;var visits=0;var cb=function(){visits+=1;};assert.throws(RangeError,function(){Array.prototype.map.call(receiver,cb);});assert.sameValue(visits,0);"# = some true := by kernel_rfl

theorem arraylike_range_wrong : checked false r#"var receiver={length:4294967296};receiver.constructor=null;var visits=0;var cb=function(){visits+=1;};assert.throws(RangeError,function(){Array.prototype.map.call(receiver,cb);});assert.sameValue(visits,1);"# = some false := by kernel_rfl

theorem foreign_array_skipped_right : checked true r#"var list=[3];var reads=0;var hidden={get:function(){reads+=1;}};var Other=$262.createRealm().global.Array;list.constructor=Other;Object.defineProperty(Array,Symbol.species,hidden);Object.defineProperty(Other,Symbol.species,hidden);var result=list.map(function(){});assert.sameValue(Object.getPrototypeOf(result),Array.prototype);assert.sameValue(reads,0);"# = some true := by kernel_rfl

theorem foreign_array_skipped_wrong : checked true r#"var list=[3];var reads=0;var hidden={get:function(){reads+=1;}};var Other=$262.createRealm().global.Array;list.constructor=Other;Object.defineProperty(Array,Symbol.species,hidden);Object.defineProperty(Other,Symbol.species,hidden);var result=list.map(function(){});assert.sameValue(Object.getPrototypeOf(result),Array.prototype);assert.sameValue(reads,1);"# = some false := by kernel_rfl

theorem foreign_array_prototype_right : checked true r#"var list=[3];var reads=0;var hidden={get:function(){reads+=1;}};var Other=$262.createRealm().global.Array;list.constructor=Other;Object.defineProperty(Array,Symbol.species,hidden);Object.defineProperty(Other,Symbol.species,hidden);var result=list.map(function(){});assert.sameValue(Object.getPrototypeOf(result),Array.prototype);"# = some true := by kernel_rfl

theorem foreign_array_prototype_wrong : checked true r#"var list=[3];var reads=0;var hidden={get:function(){reads+=1;}};var Other=$262.createRealm().global.Array;list.constructor=Other;Object.defineProperty(Array,Symbol.species,hidden);Object.defineProperty(Other,Symbol.species,hidden);var result=list.map(function(){});assert.sameValue(Object.getPrototypeOf(result),Other.prototype);"# = some false := by kernel_rfl

theorem foreign_object_consulted_right : checked true r#"var list=[];var reads=0;var Special=function(){};var Other=$262.createRealm().global.Object;list.constructor=Other;Other[Symbol.species]=Special;Object.defineProperty(Array,Symbol.species,{get:function(){reads+=1;}});var result=list.filter(function(){});assert.sameValue(Object.getPrototypeOf(result),Special.prototype);"# = some true := by kernel_rfl

theorem foreign_object_consulted_wrong : checked true r#"var list=[];var reads=0;var Special=function(){};var Other=$262.createRealm().global.Object;list.constructor=Other;Other[Symbol.species]=Special;Object.defineProperty(Array,Symbol.species,{get:function(){reads+=1;}});var result=list.filter(function(){});assert.sameValue(Object.getPrototypeOf(result),Array.prototype);"# = some false := by kernel_rfl

theorem foreign_object_no_default_right : checked true r#"var list=[];var reads=0;var Special=function(){};var Other=$262.createRealm().global.Object;list.constructor=Other;Other[Symbol.species]=Special;Object.defineProperty(Array,Symbol.species,{get:function(){reads+=1;}});var result=list.filter(function(){});assert.sameValue(Object.getPrototypeOf(result),Special.prototype);assert.sameValue(reads,0);"# = some true := by kernel_rfl

theorem foreign_object_no_default_wrong : checked true r#"var list=[];var reads=0;var Special=function(){};var Other=$262.createRealm().global.Object;list.constructor=Other;Other[Symbol.species]=Special;Object.defineProperty(Array,Symbol.species,{get:function(){reads+=1;}});var result=list.filter(function(){});assert.sameValue(Object.getPrototypeOf(result),Special.prototype);assert.sameValue(reads,1);"# = some false := by kernel_rfl

theorem inherited_constructor_right : checked false r#"var source=[1,2];var reads=0;Object.defineProperty(Array,Symbol.species,{get:function(){reads+=1;}});var out=source.map(function(){});assert.sameValue(out.length,2);assert.sameValue(reads,1);"# = some true := by kernel_rfl

theorem inherited_constructor_wrong : checked false r#"var source=[1,2];var reads=0;Object.defineProperty(Array,Symbol.species,{get:function(){reads+=1;}});var out=source.map(function(){});assert.sameValue(out.length,2);assert.sameValue(reads,0);"# = some false := by kernel_rfl

theorem null_species_right : checked false r#"var source=[1,2];source.constructor={};source.constructor[Symbol.species]=null;var result=source.map(function(){});assert(Array.isArray(result));assert.sameValue(result.length,2);"# = some true := by kernel_rfl

theorem null_species_wrong : checked false r#"var source=[1,2];source.constructor={};source.constructor[Symbol.species]=null;var result=source.map(function(){});assert(Array.isArray(result));assert.sameValue(result.length,0);"# = some false := by kernel_rfl

theorem undefined_species_right : checked false r#"var source=[1,2];source.constructor={};source.constructor[Symbol.species]=undefined;var result=source.filter(function(){});assert(Array.isArray(result));assert.sameValue(result.length,0);"# = some true := by kernel_rfl

theorem undefined_species_wrong : checked false r#"var source=[1,2];source.constructor={};source.constructor[Symbol.species]=undefined;var result=source.filter(function(){});assert(Array.isArray(result));assert.sameValue(result.length,2);"# = some false := by kernel_rfl

theorem null_constructor_right : checked false r#"var source=[];source.constructor=null;assert.throws(TypeError,function(){source.flat();});"# = some true := by kernel_rfl

theorem null_constructor_wrong : checked false r#"var source=[];source.constructor=null;assert.throws(RangeError,function(){source.flat();});"# = some false := by kernel_rfl

theorem primitive_species_right : checked false r#"var source=[1];source.constructor={};source.constructor[Symbol.species]=1;assert.throws(TypeError,function(){source.flatMap(function(x){return x;});});"# = some true := by kernel_rfl

theorem primitive_species_wrong : checked false r#"var source=[1];source.constructor={};source.constructor[Symbol.species]=1;assert.throws(Test262Error,function(){source.flatMap(function(x){return x;});});"# = some false := by kernel_rfl

theorem plain_species_right : checked false r#"var source=[];source.constructor={};source.constructor[Symbol.species]={};assert.throws(TypeError,function(){source.map(function(){});});"# = some true := by kernel_rfl

theorem plain_species_wrong : checked false r#"var source=[];source.constructor={};source.constructor[Symbol.species]={};assert.throws(RangeError,function(){source.map(function(){});});"# = some false := by kernel_rfl

theorem revoked_length_right : checked false r#"var r=Proxy.revocable([],{});var lookups=0;Object.defineProperty(r.proxy,"constructor",{get:function(){lookups+=1;}});r.revoke();assert.throws(TypeError,function(){Array.prototype.map.call(r.proxy,function(){});});assert.sameValue(lookups,0);"# = some true := by kernel_rfl

theorem revoked_length_wrong : checked false r#"var r=Proxy.revocable([],{});var lookups=0;Object.defineProperty(r.proxy,"constructor",{get:function(){lookups+=1;}});r.revoke();assert.throws(TypeError,function(){Array.prototype.map.call(r.proxy,function(){});});assert.sameValue(lookups,1);"# = some false := by kernel_rfl

theorem live_getter_right : checked false r#"var r=Proxy.revocable([],{});var lookups=0;Object.defineProperty(r.proxy,"constructor",{get:function(){lookups+=1;}});var result=Array.prototype.filter.call(r.proxy,function(){});assert.sameValue(lookups,1);"# = some true := by kernel_rfl

theorem live_getter_wrong : checked false r#"var r=Proxy.revocable([],{});var lookups=0;Object.defineProperty(r.proxy,"constructor",{get:function(){lookups+=1;}});var result=Array.prototype.filter.call(r.proxy,function(){});assert.sameValue(lookups,0);"# = some false := by kernel_rfl

theorem nested_proxy_right : checked false r#"var raw=[7];var proxy=new Proxy(new Proxy(raw,{}),{});var Custom=function(){};raw.constructor=function(){};raw.constructor[Symbol.species]=Custom;var result=Array.prototype.map.call(proxy,function(){});assert.sameValue(Object.getPrototypeOf(result),Custom.prototype);"# = some true := by kernel_rfl

theorem nested_proxy_wrong : checked false r#"var raw=[7];var proxy=new Proxy(new Proxy(raw,{}),{});var Custom=function(){};raw.constructor=function(){};raw.constructor[Symbol.species]=Custom;var result=Array.prototype.map.call(proxy,function(){});assert.sameValue(Object.getPrototypeOf(result),Array.prototype);"# = some false := by kernel_rfl

theorem first_conflict_right : checked false r#"var received=0;var step=function(){received+=1;};var C=function(n){Object.defineProperty(this,"0",{set:function(value){},configurable:false,});};var list=[9,7];list.constructor={};list.constructor[Symbol.species]=C;assert.throws(TypeError,function(){list.map(step);});assert.sameValue(received,1);"# = some true := by kernel_rfl

theorem first_conflict_wrong : checked false r#"var received=0;var step=function(){received+=1;};var C=function(n){Object.defineProperty(this,"0",{set:function(value){},configurable:false,});};var list=[9,7];list.constructor={};list.constructor[Symbol.species]=C;assert.throws(TypeError,function(){list.map(step);});assert.sameValue(received,2);"# = some false := by kernel_rfl

theorem filter_locked_slot_right : checked false r#"var received=0;var step=function(){received+=1;};var C=function(n){Object.defineProperty(this,"0",{writable:true,configurable:false,});};var list=[9,7];list.constructor={};list.constructor[Symbol.species]=C;assert.throws(TypeError,function(){list.filter(function(){return true;});});"# = some true := by kernel_rfl

theorem filter_locked_slot_wrong : checked false r#"var received=0;var step=function(){received+=1;};var C=function(n){Object.defineProperty(this,"0",{writable:true,configurable:false,});};var list=[9,7];list.constructor={};list.constructor[Symbol.species]=C;assert.throws(Test262Error,function(){list.filter(function(){return true;});});"# = some false := by kernel_rfl

theorem skip_output_right : checked false r#"var received=0;var step=function(){received+=1;};var C=function(n){Object.defineProperty(this,"0",{writable:true,configurable:false,});};var list=[9,7];list.constructor={};list.constructor[Symbol.species]=C;var result=list.filter(step);assert.sameValue(received,2);"# = some true := by kernel_rfl

theorem skip_output_wrong : checked false r#"var received=0;var step=function(){received+=1;};var C=function(n){Object.defineProperty(this,"0",{writable:true,configurable:false,});};var list=[9,7];list.constructor={};list.constructor[Symbol.species]=C;var result=list.filter(step);assert.sameValue(received,1);"# = some false := by kernel_rfl

theorem nonextensible_flat_right : checked false r#"var received=0;var step=function(){received+=1;};var C=function(n){this.length=0;Object.preventExtensions(this);};var list=[[9]];list.constructor={};list.constructor[Symbol.species]=C;assert.throws(TypeError,function(){list.flat(1);});"# = some true := by kernel_rfl

theorem nonextensible_flat_wrong : checked false r#"var received=0;var step=function(){received+=1;};var C=function(n){this.length=0;Object.preventExtensions(this);};var list=[[9]];list.constructor={};list.constructor[Symbol.species]=C;assert.throws(RangeError,function(){list.flat(1);});"# = some false := by kernel_rfl

theorem nonextensible_flat_map_right : checked false r#"var received=0;var step=function(){received+=1;};var C=function(n){this.length=0;Object.preventExtensions(this);};var list=[[9]];list.constructor={};list.constructor[Symbol.species]=C;assert.throws(TypeError,function(){list.flatMap(function(item){return item;});});"# = some true := by kernel_rfl

theorem nonextensible_flat_map_wrong : checked false r#"var received=0;var step=function(){received+=1;};var C=function(n){this.length=0;Object.preventExtensions(this);};var list=[[9]];list.constructor={};list.constructor[Symbol.species]=C;assert.throws(Test262Error,function(){list.flatMap(function(item){return item;});});"# = some false := by kernel_rfl

theorem depth_one_right : checked false r#"var values=[[3,2]];values.constructor=undefined;var out=values.flat(1);assert.sameValue(out.length,2);"# = some true := by kernel_rfl

theorem depth_one_wrong : checked false r#"var values=[[3,2]];values.constructor=undefined;var out=values.flat(1);assert.sameValue(out.length,1);"# = some false := by kernel_rfl

theorem mapper_once_right : checked false r#"var values=[[3,2]];values.constructor=undefined;var n=0;var out=values.flatMap(function(){n+=1;});assert.sameValue(n,1);"# = some true := by kernel_rfl

theorem mapper_once_wrong : checked false r#"var values=[[3,2]];values.constructor=undefined;var n=0;var out=values.flatMap(function(){n+=1;});assert.sameValue(n,2);"# = some false := by kernel_rfl

theorem flat_map_elements_right : checked false r#"var values=[[3,2]];values.constructor=undefined;var out=values.flatMap(function(v){return v;});assert.sameValue(out.length,2);"# = some true := by kernel_rfl

theorem flat_map_elements_wrong : checked false r#"var values=[[3,2]];values.constructor=undefined;var out=values.flatMap(function(v){return v;});assert.sameValue(out.length,1);"# = some false := by kernel_rfl

theorem one_construction_right : checked false r#"var visits=0;var C=function(){visits+=1;};var input=[1,2];input.constructor={};input.constructor[Symbol.species]=C;var result=input.map(function(){});assert.sameValue(Object.getPrototypeOf(result),C.prototype);assert.sameValue(visits,1);"# = some true := by kernel_rfl

theorem one_construction_wrong : checked false r#"var visits=0;var C=function(){visits+=1;};var input=[1,2];input.constructor={};input.constructor[Symbol.species]=C;var result=input.map(function(){});assert.sameValue(Object.getPrototypeOf(result),C.prototype);assert.sameValue(visits,2);"# = some false := by kernel_rfl

theorem construct_throws_right : checked false r#"var visits=0;var C=function(){throw new Test262Error();};var input=[1,2];input.constructor={};input.constructor[Symbol.species]=C;assert.throws(Test262Error,function(){input.map(function(){});});"# = some true := by kernel_rfl

theorem construct_throws_wrong : checked false r#"var visits=0;var C=function(){throw new Test262Error();};var input=[1,2];input.constructor={};input.constructor[Symbol.species]=C;assert.throws(TypeError,function(){input.map(function(){});});"# = some false := by kernel_rfl

theorem callable_before_species_right : checked false r#"var visits=0;var source=[];Object.defineProperty(source,"constructor",{get:function(){visits+=1;}});assert.throws(TypeError,function(){source.filter(42);});assert.sameValue(visits,0);"# = some true := by kernel_rfl

theorem callable_before_species_wrong : checked false r#"var visits=0;var source=[];Object.defineProperty(source,"constructor",{get:function(){visits+=1;}});assert.throws(TypeError,function(){source.filter(42);});assert.sameValue(visits,1);"# = some false := by kernel_rfl

theorem same_realm_fallback_right : checked false r#"var visits=0;var source=[];Object.defineProperty(source,"constructor",{get:function(){visits+=1;}});var out=source.map(function(){});assert(Array.isArray(out));assert.sameValue(visits,1);"# = some true := by kernel_rfl

theorem same_realm_fallback_wrong : checked false r#"var visits=0;var source=[];Object.defineProperty(source,"constructor",{get:function(){visits+=1;}});var out=source.map(function(){});assert(Array.isArray(out));assert.sameValue(visits,0);"# = some false := by kernel_rfl

theorem poisoned_mapper_right : checked false r#"var received=0;var step=function(){received+=1;};var C=function(n){Object.defineProperty(this,"0",{writable:true,configurable:false,});};var list=[9,7];list.constructor={};list.constructor[Symbol.species]=C;assert.throws(Test262Error,function(){list.map(function(){throw new Test262Error();});});assert.sameValue(received,0);"# = some true := by kernel_rfl

theorem poisoned_mapper_wrong : checked false r#"var received=0;var step=function(){received+=1;};var C=function(n){Object.defineProperty(this,"0",{writable:true,configurable:false,});};var list=[9,7];list.constructor={};list.constructor[Symbol.species]=C;assert.throws(Test262Error,function(){list.map(function(){throw new Test262Error();});});assert.sameValue(received,1);"# = some false := by kernel_rfl

theorem proxy_species_right : checked false r#"var Maker=function(){};var proxy=new Proxy(new Proxy(Maker,{}),{});var arr=[];arr.constructor={};arr.constructor[Symbol.species]=proxy;var out=arr.map(function(){});assert.sameValue(Object.getPrototypeOf(out),Maker.prototype);"# = some true := by kernel_rfl

theorem proxy_species_wrong : checked false r#"var Maker=function(){};var proxy=new Proxy(new Proxy(Maker,{}),{});var arr=[];arr.constructor={};arr.constructor[Symbol.species]=proxy;assert.throws(TypeError,function(){arr.map(function(){});});"# = some false := by kernel_rfl

theorem proxy_prototype_right : checked false r#"var Maker=function(){};var proxy=new Proxy(new Proxy(Maker,{}),{});var arr=[];arr.constructor={};arr.constructor[Symbol.species]=proxy;var out=arr.map(function(){});assert.sameValue(Object.getPrototypeOf(out),proxy.prototype);"# = some true := by kernel_rfl

theorem proxy_prototype_wrong : checked false r#"var Maker=function(){};var proxy=new Proxy(new Proxy(Maker,{}),{});var arr=[];arr.constructor={};arr.constructor[Symbol.species]=proxy;var out=arr.map(function(){});assert.sameValue(Object.getPrototypeOf(out),Array.prototype);"# = some false := by kernel_rfl

theorem proxy_throws_right : checked false r#"var Maker=function(){throw new Test262Error();};var proxy=new Proxy(new Proxy(Maker,{}),{});var arr=[];arr.constructor={};arr.constructor[Symbol.species]=proxy;assert.throws(Test262Error,function(){arr.map(function(){});});"# = some true := by kernel_rfl

theorem proxy_throws_wrong : checked false r#"var Maker=function(){throw new Test262Error();};var proxy=new Proxy(new Proxy(Maker,{}),{});var arr=[];arr.constructor={};arr.constructor[Symbol.species]=proxy;assert.throws(TypeError,function(){arr.map(function(){});});"# = some false := by kernel_rfl

theorem proxy_callback_right : checked false r#"var visits=0;var f=function(){visits+=1;};var cb=new Proxy(new Proxy(f,{}),{});var arr=[7];arr.constructor=undefined;var out=arr.map(cb);assert.sameValue(visits,1);"# = some true := by kernel_rfl

theorem proxy_callback_wrong : checked false r#"var visits=0;var f=function(){visits+=1;};var cb=new Proxy(new Proxy(f,{}),{});var arr=[7];arr.constructor=undefined;assert.throws(TypeError,function(){arr.map(cb);});"# = some false := by kernel_rfl

theorem proxy_no_constructor_right : checked false r#"var Maker={};var proxy=new Proxy(new Proxy(Maker,{}),{});var arr=[];arr.constructor={};arr.constructor[Symbol.species]=proxy;assert.throws(TypeError,function(){arr.map(function(){});});"# = some true := by kernel_rfl

theorem proxy_no_constructor_wrong : checked false r#"var Maker={};var proxy=new Proxy(new Proxy(Maker,{}),{});var arr=[];arr.constructor={};arr.constructor[Symbol.species]=proxy;assert.throws(Test262Error,function(){arr.map(function(){});});"# = some false := by kernel_rfl

theorem proxy_side_effect_right : checked false r#"var visits=0;var Maker=function(){visits+=1;};var proxy=new Proxy(new Proxy(Maker,{}),{});var arr=[];arr.constructor={};arr.constructor[Symbol.species]=proxy;var out=arr.filter(function(){});assert.sameValue(visits,1);"# = some true := by kernel_rfl

theorem proxy_side_effect_wrong : checked false r#"var visits=0;var Maker=function(){visits+=1;};var proxy=new Proxy(new Proxy(Maker,{}),{});var arr=[];arr.constructor={};arr.constructor[Symbol.species]=proxy;var out=arr.filter(function(){});assert.sameValue(visits,0);"# = some false := by kernel_rfl

end JsProof.Test262.SpeciesScripts.Controls

#print axioms JsProof.Test262.SpeciesScripts.Controls.constructor_error_right
#print axioms JsProof.Test262.SpeciesScripts.Controls.constructor_error_wrong
#print axioms JsProof.Test262.SpeciesScripts.Controls.constructor_before_call_right
#print axioms JsProof.Test262.SpeciesScripts.Controls.constructor_before_call_wrong
#print axioms JsProof.Test262.SpeciesScripts.Controls.species_error_right
#print axioms JsProof.Test262.SpeciesScripts.Controls.species_error_wrong
#print axioms JsProof.Test262.SpeciesScripts.Controls.non_array_lookup_right
#print axioms JsProof.Test262.SpeciesScripts.Controls.non_array_lookup_wrong
#print axioms JsProof.Test262.SpeciesScripts.Controls.non_array_length_right
#print axioms JsProof.Test262.SpeciesScripts.Controls.non_array_length_wrong
#print axioms JsProof.Test262.SpeciesScripts.Controls.arraylike_range_right
#print axioms JsProof.Test262.SpeciesScripts.Controls.arraylike_range_wrong
#print axioms JsProof.Test262.SpeciesScripts.Controls.foreign_array_skipped_right
#print axioms JsProof.Test262.SpeciesScripts.Controls.foreign_array_skipped_wrong
#print axioms JsProof.Test262.SpeciesScripts.Controls.foreign_array_prototype_right
#print axioms JsProof.Test262.SpeciesScripts.Controls.foreign_array_prototype_wrong
#print axioms JsProof.Test262.SpeciesScripts.Controls.foreign_object_consulted_right
#print axioms JsProof.Test262.SpeciesScripts.Controls.foreign_object_consulted_wrong
#print axioms JsProof.Test262.SpeciesScripts.Controls.foreign_object_no_default_right
#print axioms JsProof.Test262.SpeciesScripts.Controls.foreign_object_no_default_wrong
#print axioms JsProof.Test262.SpeciesScripts.Controls.inherited_constructor_right
#print axioms JsProof.Test262.SpeciesScripts.Controls.inherited_constructor_wrong
#print axioms JsProof.Test262.SpeciesScripts.Controls.null_species_right
#print axioms JsProof.Test262.SpeciesScripts.Controls.null_species_wrong
#print axioms JsProof.Test262.SpeciesScripts.Controls.undefined_species_right
#print axioms JsProof.Test262.SpeciesScripts.Controls.undefined_species_wrong
#print axioms JsProof.Test262.SpeciesScripts.Controls.null_constructor_right
#print axioms JsProof.Test262.SpeciesScripts.Controls.null_constructor_wrong
#print axioms JsProof.Test262.SpeciesScripts.Controls.primitive_species_right
#print axioms JsProof.Test262.SpeciesScripts.Controls.primitive_species_wrong
#print axioms JsProof.Test262.SpeciesScripts.Controls.plain_species_right
#print axioms JsProof.Test262.SpeciesScripts.Controls.plain_species_wrong
#print axioms JsProof.Test262.SpeciesScripts.Controls.revoked_length_right
#print axioms JsProof.Test262.SpeciesScripts.Controls.revoked_length_wrong
#print axioms JsProof.Test262.SpeciesScripts.Controls.live_getter_right
#print axioms JsProof.Test262.SpeciesScripts.Controls.live_getter_wrong
#print axioms JsProof.Test262.SpeciesScripts.Controls.nested_proxy_right
#print axioms JsProof.Test262.SpeciesScripts.Controls.nested_proxy_wrong
#print axioms JsProof.Test262.SpeciesScripts.Controls.first_conflict_right
#print axioms JsProof.Test262.SpeciesScripts.Controls.first_conflict_wrong
#print axioms JsProof.Test262.SpeciesScripts.Controls.filter_locked_slot_right
#print axioms JsProof.Test262.SpeciesScripts.Controls.filter_locked_slot_wrong
#print axioms JsProof.Test262.SpeciesScripts.Controls.skip_output_right
#print axioms JsProof.Test262.SpeciesScripts.Controls.skip_output_wrong
#print axioms JsProof.Test262.SpeciesScripts.Controls.nonextensible_flat_right
#print axioms JsProof.Test262.SpeciesScripts.Controls.nonextensible_flat_wrong
#print axioms JsProof.Test262.SpeciesScripts.Controls.nonextensible_flat_map_right
#print axioms JsProof.Test262.SpeciesScripts.Controls.nonextensible_flat_map_wrong
#print axioms JsProof.Test262.SpeciesScripts.Controls.depth_one_right
#print axioms JsProof.Test262.SpeciesScripts.Controls.depth_one_wrong
#print axioms JsProof.Test262.SpeciesScripts.Controls.mapper_once_right
#print axioms JsProof.Test262.SpeciesScripts.Controls.mapper_once_wrong
#print axioms JsProof.Test262.SpeciesScripts.Controls.flat_map_elements_right
#print axioms JsProof.Test262.SpeciesScripts.Controls.flat_map_elements_wrong
#print axioms JsProof.Test262.SpeciesScripts.Controls.one_construction_right
#print axioms JsProof.Test262.SpeciesScripts.Controls.one_construction_wrong
#print axioms JsProof.Test262.SpeciesScripts.Controls.construct_throws_right
#print axioms JsProof.Test262.SpeciesScripts.Controls.construct_throws_wrong
#print axioms JsProof.Test262.SpeciesScripts.Controls.callable_before_species_right
#print axioms JsProof.Test262.SpeciesScripts.Controls.callable_before_species_wrong
#print axioms JsProof.Test262.SpeciesScripts.Controls.same_realm_fallback_right
#print axioms JsProof.Test262.SpeciesScripts.Controls.same_realm_fallback_wrong
#print axioms JsProof.Test262.SpeciesScripts.Controls.poisoned_mapper_right
#print axioms JsProof.Test262.SpeciesScripts.Controls.poisoned_mapper_wrong
#print axioms JsProof.Test262.SpeciesScripts.Controls.proxy_species_right
#print axioms JsProof.Test262.SpeciesScripts.Controls.proxy_species_wrong
#print axioms JsProof.Test262.SpeciesScripts.Controls.proxy_prototype_right
#print axioms JsProof.Test262.SpeciesScripts.Controls.proxy_prototype_wrong
#print axioms JsProof.Test262.SpeciesScripts.Controls.proxy_throws_right
#print axioms JsProof.Test262.SpeciesScripts.Controls.proxy_throws_wrong
#print axioms JsProof.Test262.SpeciesScripts.Controls.proxy_callback_right
#print axioms JsProof.Test262.SpeciesScripts.Controls.proxy_callback_wrong
#print axioms JsProof.Test262.SpeciesScripts.Controls.proxy_no_constructor_right
#print axioms JsProof.Test262.SpeciesScripts.Controls.proxy_no_constructor_wrong
#print axioms JsProof.Test262.SpeciesScripts.Controls.proxy_side_effect_right
#print axioms JsProof.Test262.SpeciesScripts.Controls.proxy_side_effect_wrong
