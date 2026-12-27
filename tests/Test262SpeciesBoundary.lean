import Test262Species
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.SpeciesScripts.Boundary

private def accepted (cross : Bool) (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse cross ts).isSome
  | .error _ => false

theorem wrong_host_profile : accepted false "var list=[3];var reads=0;var hidden={get:function(){reads+=1;}};var Other=$262.createRealm().global.Array;list.constructor=Other;Object.defineProperty(Array,Symbol.species,hidden);Object.defineProperty(Other,Symbol.species,hidden);var result=list.map(function(){});assert.sameValue(Object.getPrototypeOf(result),Array.prototype);assert.sameValue(reads,0);" = false := by kernel_rfl

theorem host_profile_without_realm : accepted true "var source=[1,2];source.constructor={};source.constructor[Symbol.species]=null;var result=source.map(function(){});assert(Array.isArray(result));assert.sameValue(result.length,2);" = false := by kernel_rfl

theorem second_realm : accepted true "var Second=$262.createRealm().global.Object;var list=[3];var reads=0;var hidden={get:function(){reads+=1;}};var Other=$262.createRealm().global.Array;list.constructor=Other;Object.defineProperty(Array,Symbol.species,hidden);Object.defineProperty(Other,Symbol.species,hidden);var result=list.map(function(){});assert.sameValue(Object.getPrototypeOf(result),Array.prototype);assert.sameValue(reads,0);" = false := by kernel_rfl

theorem unmodeled_host : accepted true "var list=[3];var reads=0;var hidden={get:function(){reads+=1;}};var Other=$262.createRealm().global.Map;list.constructor=Other;Object.defineProperty(Array,Symbol.species,hidden);Object.defineProperty(Other,Symbol.species,hidden);var result=list.map(function(){});assert.sameValue(Object.getPrototypeOf(result),Array.prototype);assert.sameValue(reads,0);" = false := by kernel_rfl

theorem implicit_realm : accepted true "var list=[3];var reads=0;var hidden={get:function(){reads+=1;}};var Other=Array;list.constructor=Other;Object.defineProperty(Array,Symbol.species,hidden);Object.defineProperty(Other,Symbol.species,hidden);var result=list.map(function(){});assert.sameValue(Object.getPrototypeOf(result),Array.prototype);assert.sameValue(reads,0);" = false := by kernel_rfl

theorem host_alias : accepted false "var host=$262;var source=[1,2];source.constructor={};source.constructor[Symbol.species]=null;var result=source.map(function(){});assert(Array.isArray(result));assert.sameValue(result.length,2);" = false := by kernel_rfl

theorem species_as_string : accepted false "var source=[1,2];source.constructor={};source.constructor[\"Symbol.species\"]=null;var result=source.map(function(){});assert(Array.isArray(result));assert.sameValue(result.length,2);" = false := by kernel_rfl

theorem wrong_well_known_symbol : accepted false "var source=[1,2];source.constructor={};source.constructor[Symbol.iterator]=null;var result=source.map(function(){});assert(Array.isArray(result));assert.sameValue(result.length,2);" = false := by kernel_rfl

theorem wrong_symbol_receiver : accepted false "var source=[1,2];source.constructor={};source.constructor[Ctor.species]=null;var result=source.map(function(){});assert(Array.isArray(result));assert.sameValue(result.length,2);" = false := by kernel_rfl

theorem ordinary_species_name : accepted false "var source=[1,2];source.constructor={};source.constructor.species=null;var result=source.map(function(){});assert(Array.isArray(result));assert.sameValue(result.length,2);" = false := by kernel_rfl

theorem poisoned_getter_asi : accepted false "var source=[9];var calls=0;var fn=function(){calls+=1;};Object.defineProperty(source,\"constructor\",{get:function(){throw\nnew Test262Error();}});assert.throws(Test262Error,function(){source.map(fn);});" = false := by kernel_rfl

theorem return_asi : accepted false "var values=[[3,2]];values.constructor=undefined;var out=values.flatMap(function(v){return\rv;});assert.sameValue(out.length,2);" = false := by kernel_rfl

theorem comment_asi : accepted false "var values=[[3,2]];values.constructor=undefined;var out=values.flatMap(function(v){return/*\n*/v;});assert.sameValue(out.length,2);" = false := by kernel_rfl

theorem callback_not_identity : accepted false "var values=[[3,2]];values.constructor=undefined;var out=values.flatMap(function(v){return x;});assert.sameValue(out.length,2);" = false := by kernel_rfl

theorem multi_formal : accepted false "var values=[[3,2]];values.constructor=undefined;var out=values.flatMap(function(v,w){return v;});assert.sameValue(out.length,2);" = false := by kernel_rfl

theorem replacement_constructor : accepted false "Array.prototype.constructor={};var source=[1,2];source.constructor={};source.constructor[Symbol.species]=null;var result=source.map(function(){});assert(Array.isArray(result));assert.sameValue(result.length,2);" = false := by kernel_rfl

theorem wrong_key : accepted false "var received=0;var step=function(){received+=1;};var C=function(n){Object.defineProperty(this,\"1\",{set:function(value){},configurable:false,});};var list=[9,7];list.constructor={};list.constructor[Symbol.species]=C;assert.throws(TypeError,function(){list.map(step);});assert.sameValue(received,1);" = false := by kernel_rfl

theorem different_target : accepted false "var received=0;var step=function(){received+=1;};var C=function(n){Object.defineProperty(list,\"0\",{set:function(value){},configurable:false,});};var list=[9,7];list.constructor={};list.constructor[Symbol.species]=C;assert.throws(TypeError,function(){list.map(step);});assert.sameValue(received,1);" = false := by kernel_rfl

theorem protected_false : accepted false "var received=0;var step=function(){received+=1;};var C=function(n){Object.defineProperty(this,\"0\",{set:function(value){},configurable:true,});};var list=[9,7];list.constructor={};list.constructor[Symbol.species]=C;assert.throws(TypeError,function(){list.map(step);});assert.sameValue(received,1);" = false := by kernel_rfl

theorem attribute_override : accepted false "var received=0;var step=function(){received+=1;};var C=function(n){Object.defineProperty(this,\"0\",{set:function(value){},configurable:false,writable:true,});};var list=[9,7];list.constructor={};list.constructor[Symbol.species]=C;assert.throws(TypeError,function(){list.map(step);});assert.sameValue(received,1);" = false := by kernel_rfl

theorem custom_setter : accepted false "var received=0;var step=function(){received+=1;};var C=function(n){Object.defineProperty(this,\"0\",{set:function(value){received+=1;},configurable:false,});};var list=[9,7];list.constructor={};list.constructor[Symbol.species]=C;assert.throws(TypeError,function(){list.map(step);});assert.sameValue(received,1);" = false := by kernel_rfl

theorem unmodeled_proxy_handler : accepted false "var r=Proxy.revocable([],{get:function(){}});var lookups=0;Object.defineProperty(r.proxy,\"constructor\",{get:function(){lookups+=1;}});r.revoke();assert.throws(TypeError,function(){Array.prototype.map.call(r.proxy,function(){});});assert.sameValue(lookups,0);" = false := by kernel_rfl

theorem unsupported_proxy_receiver : accepted false "var r=Proxy.revocable({},{});var lookups=0;Object.defineProperty(r.proxy,\"constructor\",{get:function(){lookups+=1;}});r.revoke();assert.throws(TypeError,function(){Array.prototype.map.call(r.proxy,function(){});});assert.sameValue(lookups,0);" = false := by kernel_rfl

theorem explicit_depth : accepted false "var values=[[3,2]];values.constructor=undefined;var out=values.flat(2);assert.sameValue(out.length,2);" = false := by kernel_rfl

theorem flat_iterator : accepted false "var values=[[3,2]];values.constructor=undefined;var out=values.flat(...values);assert.sameValue(out.length,2);" = false := by kernel_rfl

theorem wrong_constructor_argument : accepted false "var source=[9];var calls=0;var fn=function(){calls+=1;};Object.defineProperty(source,\"constructor\",{get:function(){throw new RangeError();}});assert.throws(Test262Error,function(){source.map(fn);});" = false := by kernel_rfl

theorem missing_evidence : accepted false "var source=[];source.constructor=null;" = false := by kernel_rfl

theorem no_feature : accepted false "var source=[];var result=source.map(function(){});assert(Array.isArray(result));" = false := by kernel_rfl

theorem extra_after_assertion : accepted false "var source=[1,2];source.constructor={};source.constructor[Symbol.species]=null;var result=source.map(function(){});assert(Array.isArray(result));assert.sameValue(result.length,2);throw 1;" = false := by kernel_rfl

theorem unexpected_directive : accepted false "\"use strict\";var source=[1,2];source.constructor={};source.constructor[Symbol.species]=null;var result=source.map(function(){});assert(Array.isArray(result));assert.sameValue(result.length,2);" = false := by kernel_rfl

theorem dynamic_eval : accepted false "var source=[1,2];source.constructor={};source.constructor[Symbol.species]=eval('null');var result=source.map(function(){});assert(Array.isArray(result));assert.sameValue(result.length,2);" = false := by kernel_rfl

theorem wrong_presence : accepted false "var source=[1,2];source.constructor={};source.constructor[Symbol.species]=null;var result=source.map(function(){});assert(Array.isArray(result),0);assert.sameValue(result.length,2);" = false := by kernel_rfl

theorem wrong_global : accepted true "var $262={};var list=[3];var reads=0;var hidden={get:function(){reads+=1;}};var Other=$262.createRealm().global.Array;list.constructor=Other;Object.defineProperty(Array,Symbol.species,hidden);Object.defineProperty(Other,Symbol.species,hidden);var result=list.map(function(){});assert.sameValue(Object.getPrototypeOf(result),Array.prototype);assert.sameValue(reads,0);" = false := by kernel_rfl

theorem shadow_Array : accepted false "var Array=1;var source=[1,2];source.constructor={};source.constructor[Symbol.species]=null;var result=source.map(function(){});assert(Array.isArray(result));assert.sameValue(result.length,2);" = false := by kernel_rfl

theorem shadow_Object : accepted false "var Object=1;var source=[1,2];source.constructor={};source.constructor[Symbol.species]=null;var result=source.map(function(){});assert(Array.isArray(result));assert.sameValue(result.length,2);" = false := by kernel_rfl

theorem shadow_Proxy : accepted false "var Proxy=1;var source=[1,2];source.constructor={};source.constructor[Symbol.species]=null;var result=source.map(function(){});assert(Array.isArray(result));assert.sameValue(result.length,2);" = false := by kernel_rfl

theorem shadow_Symbol : accepted false "var Symbol=1;var source=[1,2];source.constructor={};source.constructor[Symbol.species]=null;var result=source.map(function(){});assert(Array.isArray(result));assert.sameValue(result.length,2);" = false := by kernel_rfl

theorem shadow_Test262Error : accepted false "var Test262Error=1;var source=[1,2];source.constructor={};source.constructor[Symbol.species]=null;var result=source.map(function(){});assert(Array.isArray(result));assert.sameValue(result.length,2);" = false := by kernel_rfl

theorem shadow_assert : accepted false "var assert=1;var source=[1,2];source.constructor={};source.constructor[Symbol.species]=null;var result=source.map(function(){});assert(Array.isArray(result));assert.sameValue(result.length,2);" = false := by kernel_rfl

theorem shadow_undefined : accepted false "var undefined=1;var source=[1,2];source.constructor={};source.constructor[Symbol.species]=null;var result=source.map(function(){});assert(Array.isArray(result));assert.sameValue(result.length,2);" = false := by kernel_rfl

theorem shadow_globalThis : accepted false "var globalThis=1;var source=[1,2];source.constructor={};source.constructor[Symbol.species]=null;var result=source.map(function(){});assert(Array.isArray(result));assert.sameValue(result.length,2);" = false := by kernel_rfl

theorem shadow_arguments : accepted false "var arguments=1;var source=[1,2];source.constructor={};source.constructor[Symbol.species]=null;var result=source.map(function(){});assert(Array.isArray(result));assert.sameValue(result.length,2);" = false := by kernel_rfl

theorem shadow_eval : accepted false "var eval=1;var source=[1,2];source.constructor={};source.constructor[Symbol.species]=null;var result=source.map(function(){});assert(Array.isArray(result));assert.sameValue(result.length,2);" = false := by kernel_rfl

theorem shadow_constructor : accepted false "var constructor=1;var source=[1,2];source.constructor={};source.constructor[Symbol.species]=null;var result=source.map(function(){});assert(Array.isArray(result));assert.sameValue(result.length,2);" = false := by kernel_rfl

theorem shadow_toString : accepted false "var toString=1;var source=[1,2];source.constructor={};source.constructor[Symbol.species]=null;var result=source.map(function(){});assert(Array.isArray(result));assert.sameValue(result.length,2);" = false := by kernel_rfl

theorem api_formal_shadow : accepted false "var received=0;var step=function(){received+=1;};var C=function(Object){Object.defineProperty(this,\"0\",{set:function(value){},configurable:false,});};var list=[9,7];list.constructor={};list.constructor[Symbol.species]=C;assert.throws(TypeError,function(){list.map(step);});assert.sameValue(received,1);" = false := by kernel_rfl

theorem setter_formal_shadow : accepted false "var received=0;var step=function(){received+=1;};var C=function(n){Object.defineProperty(this,\"0\",{set:function(assert){},configurable:false,});};var list=[9,7];list.constructor={};list.constructor[Symbol.species]=C;assert.throws(TypeError,function(){list.map(step);});assert.sameValue(received,1);" = false := by kernel_rfl

theorem shadow_assignment : accepted false "var visits=0;var C=function(visits){visits+=1;};var input=[1,2];input.constructor={};input.constructor[Symbol.species]=C;var result=input.map(function(){});assert.sameValue(Object.getPrototypeOf(result),C.prototype);assert.sameValue(visits,1);" = false := by kernel_rfl

end JsProof.Test262.SpeciesScripts.Boundary

#print axioms JsProof.Test262.SpeciesScripts.Boundary.wrong_host_profile
#print axioms JsProof.Test262.SpeciesScripts.Boundary.host_profile_without_realm
#print axioms JsProof.Test262.SpeciesScripts.Boundary.second_realm
#print axioms JsProof.Test262.SpeciesScripts.Boundary.unmodeled_host
#print axioms JsProof.Test262.SpeciesScripts.Boundary.implicit_realm
#print axioms JsProof.Test262.SpeciesScripts.Boundary.host_alias
#print axioms JsProof.Test262.SpeciesScripts.Boundary.species_as_string
#print axioms JsProof.Test262.SpeciesScripts.Boundary.wrong_well_known_symbol
#print axioms JsProof.Test262.SpeciesScripts.Boundary.wrong_symbol_receiver
#print axioms JsProof.Test262.SpeciesScripts.Boundary.ordinary_species_name
#print axioms JsProof.Test262.SpeciesScripts.Boundary.poisoned_getter_asi
#print axioms JsProof.Test262.SpeciesScripts.Boundary.return_asi
#print axioms JsProof.Test262.SpeciesScripts.Boundary.comment_asi
#print axioms JsProof.Test262.SpeciesScripts.Boundary.callback_not_identity
#print axioms JsProof.Test262.SpeciesScripts.Boundary.multi_formal
#print axioms JsProof.Test262.SpeciesScripts.Boundary.replacement_constructor
#print axioms JsProof.Test262.SpeciesScripts.Boundary.wrong_key
#print axioms JsProof.Test262.SpeciesScripts.Boundary.different_target
#print axioms JsProof.Test262.SpeciesScripts.Boundary.protected_false
#print axioms JsProof.Test262.SpeciesScripts.Boundary.attribute_override
#print axioms JsProof.Test262.SpeciesScripts.Boundary.custom_setter
#print axioms JsProof.Test262.SpeciesScripts.Boundary.unmodeled_proxy_handler
#print axioms JsProof.Test262.SpeciesScripts.Boundary.unsupported_proxy_receiver
#print axioms JsProof.Test262.SpeciesScripts.Boundary.explicit_depth
#print axioms JsProof.Test262.SpeciesScripts.Boundary.flat_iterator
#print axioms JsProof.Test262.SpeciesScripts.Boundary.wrong_constructor_argument
#print axioms JsProof.Test262.SpeciesScripts.Boundary.missing_evidence
#print axioms JsProof.Test262.SpeciesScripts.Boundary.no_feature
#print axioms JsProof.Test262.SpeciesScripts.Boundary.extra_after_assertion
#print axioms JsProof.Test262.SpeciesScripts.Boundary.unexpected_directive
#print axioms JsProof.Test262.SpeciesScripts.Boundary.dynamic_eval
#print axioms JsProof.Test262.SpeciesScripts.Boundary.wrong_presence
#print axioms JsProof.Test262.SpeciesScripts.Boundary.wrong_global
#print axioms JsProof.Test262.SpeciesScripts.Boundary.shadow_Array
#print axioms JsProof.Test262.SpeciesScripts.Boundary.shadow_Object
#print axioms JsProof.Test262.SpeciesScripts.Boundary.shadow_Proxy
#print axioms JsProof.Test262.SpeciesScripts.Boundary.shadow_Symbol
#print axioms JsProof.Test262.SpeciesScripts.Boundary.shadow_Test262Error
#print axioms JsProof.Test262.SpeciesScripts.Boundary.shadow_assert
#print axioms JsProof.Test262.SpeciesScripts.Boundary.shadow_undefined
#print axioms JsProof.Test262.SpeciesScripts.Boundary.shadow_globalThis
#print axioms JsProof.Test262.SpeciesScripts.Boundary.shadow_arguments
#print axioms JsProof.Test262.SpeciesScripts.Boundary.shadow_eval
#print axioms JsProof.Test262.SpeciesScripts.Boundary.shadow_constructor
#print axioms JsProof.Test262.SpeciesScripts.Boundary.shadow_toString
#print axioms JsProof.Test262.SpeciesScripts.Boundary.api_formal_shadow
#print axioms JsProof.Test262.SpeciesScripts.Boundary.setter_formal_shadow
#print axioms JsProof.Test262.SpeciesScripts.Boundary.shadow_assignment
