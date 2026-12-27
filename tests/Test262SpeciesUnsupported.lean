import Test262Species
import Test262Reflexivity

/-! Well-formed scripts that leave the supported execution domain. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SpeciesScripts.Unsupported

private def checked (cross : Bool) (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse cross ts with
    | some ss => some (check cross ss)
    | none => none
  | .error _ => none

theorem missing_receiver : checked false r#"var source=[1,2];source.constructor={};source.constructor[Symbol.species]=null;var result=missing.map(function(){});assert(Array.isArray(result));assert.sameValue(result.length,2);"# = some false := by kernel_rfl

theorem missing_source_binding : checked false r#"source=[1,2];source.constructor={};source.constructor[Symbol.species]=null;var result=source.map(function(){});assert(Array.isArray(result));assert.sameValue(result.length,2);"# = some false := by kernel_rfl

theorem duplicate_variable : checked false r#"var source=1;var source=[1,2];source.constructor={};source.constructor[Symbol.species]=null;var result=source.map(function(){});assert(Array.isArray(result));assert.sameValue(result.length,2);"# = some false := by kernel_rfl

theorem receiver_primitive : checked false r#"var source=7;source.constructor={};source.constructor[Symbol.species]=null;var result=source.map(function(){});assert(Array.isArray(result));assert.sameValue(result.length,2);"# = some false := by kernel_rfl

theorem bad_method_owner : checked false r#"var source={length:1};source.constructor={};source.constructor[Symbol.species]=null;var result=source.map(function(){});assert(Array.isArray(result));assert.sameValue(result.length,2);"# = some false := by kernel_rfl

theorem no_constructor_binding : checked false r#"var source=[1,2];source.constructor[Symbol.species]=null;var result=source.map(function(){});assert(Array.isArray(result));assert.sameValue(result.length,2);"# = some false := by kernel_rfl

theorem unbound_constructor : checked false r#"var source=[1,2];source.constructor=missing;source.constructor[Symbol.species]=null;var result=source.map(function(){});assert(Array.isArray(result));assert.sameValue(result.length,2);"# = some false := by kernel_rfl

theorem unbound_species : checked false r#"var source=[1,2];source.constructor={};source.constructor[Symbol.species]=missing;var result=source.map(function(){});assert(Array.isArray(result));assert.sameValue(result.length,2);"# = some false := by kernel_rfl

theorem unknown_prototype : checked false r#"var raw=[7];var proxy=new Proxy(new Proxy(raw,{}),{});var Custom=function(){};raw.constructor=function(){};raw.constructor[Symbol.species]=Custom;var result=Array.prototype.map.call(proxy,function(){});assert.sameValue(Object.getPrototypeOf(result),Missing.prototype);"# = some false := by kernel_rfl

theorem invalid_revocation : checked false r#"var r=Proxy.revocable([],{});var lookups=0;Object.defineProperty(r.proxy,"constructor",{get:function(){lookups+=1;}});lookups.revoke();var result=Array.prototype.filter.call(r.proxy,function(){});assert.sameValue(lookups,1);"# = some false := by kernel_rfl

theorem twice_locked : checked false r#"var source=[9];var calls=0;var fn=function(){calls+=1;};Object.defineProperty(source,"constructor",{get:function(){throw new Test262Error();}});Object.defineProperty(source,"constructor",{get:function(){}});assert.throws(Test262Error,function(){source.map(fn);});"# = some false := by kernel_rfl

theorem write_to_readonly : checked false r#"var source=[9];var calls=0;var fn=function(){calls+=1;};Object.defineProperty(source,"constructor",{get:function(){throw new Test262Error();}});source.constructor=0;assert.throws(Test262Error,function(){source.map(fn);});"# = some false := by kernel_rfl

theorem foreign_constructor_exotic : checked true r#"var list=[3];var reads=0;var hidden={get:function(){reads+=1;}};var Other=$262.createRealm().global.Array;list.constructor={};list.constructor[Symbol.species]=Other;Object.defineProperty(Array,Symbol.species,hidden);Object.defineProperty(Other,Symbol.species,hidden);var result=list.map(function(){});assert.sameValue(Object.getPrototypeOf(result),Array.prototype);assert.sameValue(reads,0);"# = some false := by kernel_rfl

theorem species_descriptor_unknown : checked true r#"var list=[3];var reads=0;var hidden={};var Other=$262.createRealm().global.Array;list.constructor=Other;Object.defineProperty(Array,Symbol.species,hidden);Object.defineProperty(Other,Symbol.species,hidden);var result=list.map(function(){});assert.sameValue(Object.getPrototypeOf(result),Array.prototype);assert.sameValue(reads,0);"# = some false := by kernel_rfl

theorem missing_callback : checked false r#"var source=[1,2];source.constructor={};source.constructor[Symbol.species]=null;var result=source.map(absent);assert(Array.isArray(result));assert.sameValue(result.length,2);"# = some false := by kernel_rfl

theorem unknown_counter : checked false r#"var visits=0;var C=function(){absent+=1;};var input=[1,2];input.constructor={};input.constructor[Symbol.species]=C;var result=input.map(function(){});assert.sameValue(Object.getPrototypeOf(result),C.prototype);assert.sameValue(visits,1);"# = some false := by kernel_rfl

theorem non_numeric_counter : checked false r#"var visits=true;var C=function(){visits+=1;};var input=[1,2];input.constructor={};input.constructor[Symbol.species]=C;var result=input.map(function(){});assert.sameValue(Object.getPrototypeOf(result),C.prototype);assert.sameValue(visits,1);"# = some false := by kernel_rfl

theorem bad_assertion_owner : checked false r#"var obj={length:0};var visits=0;Object.defineProperty(obj,"constructor",{get:function(){visits+=1;}});var result=Array.prototype.map.call(obj,function(){});assert(Array.isArray(result));assert.sameValue(absent.length,0);"# = some false := by kernel_rfl

theorem no_prototype_value : checked false r#"var raw=[7];var proxy=new Proxy(new Proxy(raw,{}),{});var Custom=function(){};raw.constructor=function(){};raw.constructor[Symbol.species]=Custom;var result=Array.prototype.map.call(proxy,function(){});assert.sameValue(Object.getPrototypeOf(result),raw.prototype);"# = some false := by kernel_rfl

theorem failing_invocation_binding : checked false r#"var source=[1,2];source.constructor={};source.constructor[Symbol.species]=null;result=source.map(function(){});assert(Array.isArray(result));assert.sameValue(result.length,2);"# = some false := by kernel_rfl

theorem unsupported_getter_body : checked false r#"var source=[9];var calls=0;var fn=function(){calls+=1;};Object.defineProperty(source,"constructor",{get:function(){this.length=0;Object.preventExtensions(this);}});assert.throws(Test262Error,function(){source.map(fn);});"# = some false := by kernel_rfl

theorem bad_revocation_owner : checked false r#"var r=Proxy.revocable([],{});var lookups=0;Object.defineProperty(r.proxy,"constructor",{get:function(){lookups+=1;}});missing.revoke();assert.throws(TypeError,function(){Array.prototype.map.call(r.proxy,function(){});});assert.sameValue(lookups,0);"# = some false := by kernel_rfl

theorem foreign_assignment : checked true r#"var list=[3];var reads=0;var hidden={get:function(){reads+=1;}};var Other=$262.createRealm().global.Array;Other[Symbol.species]=null;list.constructor=Other;Object.defineProperty(Array,Symbol.species,hidden);Object.defineProperty(Other,Symbol.species,hidden);var result=list.map(function(){});assert.sameValue(Object.getPrototypeOf(result),Array.prototype);assert.sameValue(reads,0);"# = some false := by kernel_rfl

end JsProof.Test262.SpeciesScripts.Unsupported

#print axioms JsProof.Test262.SpeciesScripts.Unsupported.missing_receiver
#print axioms JsProof.Test262.SpeciesScripts.Unsupported.missing_source_binding
#print axioms JsProof.Test262.SpeciesScripts.Unsupported.duplicate_variable
#print axioms JsProof.Test262.SpeciesScripts.Unsupported.receiver_primitive
#print axioms JsProof.Test262.SpeciesScripts.Unsupported.bad_method_owner
#print axioms JsProof.Test262.SpeciesScripts.Unsupported.no_constructor_binding
#print axioms JsProof.Test262.SpeciesScripts.Unsupported.unbound_constructor
#print axioms JsProof.Test262.SpeciesScripts.Unsupported.unbound_species
#print axioms JsProof.Test262.SpeciesScripts.Unsupported.unknown_prototype
#print axioms JsProof.Test262.SpeciesScripts.Unsupported.invalid_revocation
#print axioms JsProof.Test262.SpeciesScripts.Unsupported.twice_locked
#print axioms JsProof.Test262.SpeciesScripts.Unsupported.write_to_readonly
#print axioms JsProof.Test262.SpeciesScripts.Unsupported.foreign_constructor_exotic
#print axioms JsProof.Test262.SpeciesScripts.Unsupported.species_descriptor_unknown
#print axioms JsProof.Test262.SpeciesScripts.Unsupported.missing_callback
#print axioms JsProof.Test262.SpeciesScripts.Unsupported.unknown_counter
#print axioms JsProof.Test262.SpeciesScripts.Unsupported.non_numeric_counter
#print axioms JsProof.Test262.SpeciesScripts.Unsupported.bad_assertion_owner
#print axioms JsProof.Test262.SpeciesScripts.Unsupported.no_prototype_value
#print axioms JsProof.Test262.SpeciesScripts.Unsupported.failing_invocation_binding
#print axioms JsProof.Test262.SpeciesScripts.Unsupported.unsupported_getter_body
#print axioms JsProof.Test262.SpeciesScripts.Unsupported.bad_revocation_owner
#print axioms JsProof.Test262.SpeciesScripts.Unsupported.foreign_assignment
