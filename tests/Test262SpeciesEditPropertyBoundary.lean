import Test262SpeciesEditProperty
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.SpeciesEditProperties.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem restricted_return : accepted "var Produce=function(size){var buffer=new Array(0);Object.defineProperty(buffer,\"0\",{enumerable:false,value:3,configurable:true,writable:false,});return\nbuffer;};var list=[6,9];list.constructor={};list.constructor[Symbol.species]=Produce;var out=list.slice(1);verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:9});" = false := by kernel_rfl

theorem restricted_cr : accepted "var Produce=function(size){var buffer=new Array(0);Object.defineProperty(buffer,\"0\",{enumerable:false,value:3,configurable:true,writable:false,});return\rbuffer;};var list=[6,9];list.constructor={};list.constructor[Symbol.species]=Produce;var out=list.slice(1);verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:9});" = false := by kernel_rfl

theorem wrong_receiver : accepted "var Produce=function(size){var buffer=new Array(0);Object.defineProperty(size,\"0\",{enumerable:false,value:3,configurable:true,writable:false,});return buffer;};var list=[6,9];list.constructor={};list.constructor[Symbol.species]=Produce;var out=list.slice(1);verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:9});" = false := by kernel_rfl

theorem different_object : accepted "var Produce=function(size){var buffer=new Array(0);Object.defineProperty(buffer,\"0\",{enumerable:false,value:3,configurable:true,writable:false,});return size;};var list=[6,9];list.constructor={};list.constructor[Symbol.species]=Produce;var out=list.slice(1);verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:9});" = false := by kernel_rfl

theorem hidden_key : accepted "var Produce=function(size){var buffer=new Array(0);Object.defineProperty(buffer,\"00\",{enumerable:false,value:3,configurable:true,writable:false,});return buffer;};var list=[6,9];list.constructor={};list.constructor[Symbol.species]=Produce;var out=list.slice(1);verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:9});" = false := by kernel_rfl

theorem unsupported_index : accepted "var Produce=function(size){var buffer=new Array(0);Object.defineProperty(buffer,\"1\",{enumerable:false,value:3,configurable:true,writable:false,});return buffer;};var list=[6,9];list.constructor={};list.constructor[Symbol.species]=Produce;var out=list.slice(1);verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:9});" = false := by kernel_rfl

theorem unsupported_observation_key : accepted "var Produce=function(size){var buffer=new Array(0);Object.defineProperty(buffer,\"0\",{enumerable:false,value:3,configurable:true,writable:false,});return buffer;};var list=[6,9];list.constructor={};list.constructor[Symbol.species]=Produce;var out=list.slice(1);verifyProperty(out,1,{writable:true,enumerable:true,configurable:true,value:9});" = false := by kernel_rfl

theorem value_expression : accepted "var Produce=function(size){var buffer=new Array(0);Object.defineProperty(buffer,\"0\",{enumerable:false,value:Math.pow(2,32)-1,configurable:true,writable:false,});return buffer;};var list=[6,9];list.constructor={};list.constructor[Symbol.species]=Produce;var out=list.slice(1);verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:9});" = false := by kernel_rfl

theorem expected_value_expression : accepted "var Produce=function(size){var buffer=new Array(0);Object.defineProperty(buffer,\"0\",{enumerable:false,value:3,configurable:true,writable:false,});return buffer;};var list=[6,9];list.constructor={};list.constructor[Symbol.species]=Produce;var out=list.slice(1);verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:Number.MAX_SAFE_INTEGER-1});" = false := by kernel_rfl

theorem incorrect_target : accepted "var Produce=function(size){var buffer=new Array(0);Object.defineProperty(buffer,\"0\",{enumerable:false,value:3,configurable:true,writable:false,});return buffer;};var list=[6,9];list.constructor={};list.constructor[Symbol.species]=Produce;var out=list.slice(1);verifyProperty(list,0,{writable:true,enumerable:true,configurable:true,value:9});" = false := by kernel_rfl

theorem result_alias : accepted "var Produce=function(size){var buffer=new Array(0);Object.defineProperty(buffer,\"0\",{enumerable:false,value:3,configurable:true,writable:false,});return buffer;};var list=[6,9];list.constructor={};list.constructor[Symbol.species]=Produce;var list=list.slice(1);verifyProperty(list,0,{writable:true,enumerable:true,configurable:true,value:9});" = false := by kernel_rfl

theorem call_expression : accepted "var Produce=function(size){var buffer=new Array(0);Object.defineProperty(buffer,\"0\",{enumerable:false,value:3,configurable:true,writable:false,});return buffer;};var list=[6,9];list.constructor={};list.constructor[Symbol.species]=Produce;var out=list.slice(extra());verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:9});" = false := by kernel_rfl

theorem attribute_default : accepted "var Produce=function(size){var buffer=new Array(0);Object.defineProperty(buffer,\"0\",{enumerable:false,value:3,writable:false,});return buffer;};var list=[6,9];list.constructor={};list.constructor[Symbol.species]=Produce;var out=list.slice(1);verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:9});" = false := by kernel_rfl

theorem expected_default : accepted "var Produce=function(size){var buffer=new Array(0);Object.defineProperty(buffer,\"0\",{enumerable:false,value:3,configurable:true,writable:false,});return buffer;};var list=[6,9];list.constructor={};list.constructor[Symbol.species]=Produce;var out=list.slice(1);verifyProperty(out,0,{writable:true,enumerable:true,value:9});" = false := by kernel_rfl

theorem non_boolean_flag : accepted "var Produce=function(size){var buffer=new Array(0);Object.defineProperty(buffer,\"0\",{enumerable:false,value:3,configurable:true,writable:1,});return buffer;};var list=[6,9];list.constructor={};list.constructor[Symbol.species]=Produce;var out=list.slice(1);verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:9});" = false := by kernel_rfl

theorem duplicate_field : accepted "var Produce=function(size){var buffer=new Array(0);Object.defineProperty(buffer,\"0\",{enumerable:false,value:1,value:3,configurable:true,writable:false,});return buffer;};var list=[6,9];list.constructor={};list.constructor[Symbol.species]=Produce;var out=list.slice(1);verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:9});" = false := by kernel_rfl

theorem duplicate_expected : accepted "var Produce=function(size){var buffer=new Array(0);Object.defineProperty(buffer,\"0\",{enumerable:false,value:3,configurable:true,writable:false,});return buffer;};var list=[6,9];list.constructor={};list.constructor[Symbol.species]=Produce;var out=list.slice(1);verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:8,value:9});" = false := by kernel_rfl

theorem off_record_getter : accepted "var Produce=function(size){var buffer=new Array(0);Object.defineProperty(buffer,\"0\",{enumerable:false,get:function(){return 3;},configurable:true,writable:false,});return buffer;};var list=[6,9];list.constructor={};list.constructor[Symbol.species]=Produce;var out=list.slice(1);verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:9});" = false := by kernel_rfl

theorem side_effect : accepted "var Produce=function(size){var buffer=new Array(0);Object.defineProperty(buffer,\"0\",{enumerable:false,value:3,configurable:true,writable:false,});return buffer;};var list=[6,9];list.constructor={};list.constructor[Symbol.species]=Produce;var out=list.slice(1);verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:out[0]});" = false := by kernel_rfl

theorem unexpected_receiver : accepted "var Produce=function(size){var buffer=new Array(0);Object.defineProperty(buffer,\"0\",{enumerable:false,value:3,configurable:true,writable:false,});return buffer;};var list=[6,9];list.constructor={};list.constructor[Symbol.iterator]=Produce;var out=list.slice(1);verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:9});" = false := by kernel_rfl

theorem changed_global : accepted "var Produce=function(size){var buffer=new Array(0);Object.defineProperty(buffer,\"0\",{enumerable:false,value:3,configurable:true,writable:false,});return buffer;};var list=[6,9];list.constructor={};list.constructor[Symbol.species]=Another;var out=list.slice(1);verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:9});" = false := by kernel_rfl

theorem restore_property : accepted "var Produce=function(size){var buffer=new Array(0);Object.defineProperty(buffer,\"0\",{enumerable:false,value:3,configurable:true,writable:false,});return buffer;};var list=[6,9];list.constructor={};list.constructor[Symbol.species]=Produce;var out=list.slice(1);verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:9},{restore:true});" = false := by kernel_rfl

theorem wrong_helper : accepted "var Produce=function(size){var buffer=new Array(0);Object.defineProperty(buffer,\"0\",{enumerable:false,value:3,configurable:true,writable:false,});return buffer;};var list=[6,9];list.constructor={};list.constructor[Symbol.species]=Produce;var out=list.slice(1);verifyEqualTo(out,0,{writable:true,enumerable:true,configurable:true,value:9});" = false := by kernel_rfl

theorem same_formal : accepted "var Produce=function(buffer){var buffer=new Array(0);Object.defineProperty(buffer,\"0\",{enumerable:false,value:3,configurable:true,writable:false,});return buffer;};var list=[6,9];list.constructor={};list.constructor[Symbol.species]=Produce;var out=list.slice(1);verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:9});" = false := by kernel_rfl

theorem fresh_alias : accepted "var Produce=function(size){var buffer=new Array(2);Object.defineProperty(buffer,\"0\",{enumerable:false,value:3,configurable:true,writable:false,});return buffer;};var list=[6,9];list.constructor={};list.constructor[Symbol.species]=Produce;var out=list.slice(1);verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:9});" = false := by kernel_rfl

theorem alias_setup : accepted "var Produce=function(size){var buffer=new Array(0);Object.defineProperty(buffer,\"0\",{enumerable:false,value:3,configurable:true,writable:false,});return buffer;};var list=[6,9];list.constructor=Produce;list.constructor[Symbol.species]=Produce;var out=list.slice(1);verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:9});" = false := by kernel_rfl

theorem aliased_arg : accepted "var list=[];list.constructor={};list.constructor[Symbol.species]=function(size){var buffer=new Array(0);Object.defineProperty(buffer,\"0\",{enumerable:false,value:3,configurable:true,writable:false,});return buffer;};var out=list.concat(list);verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:6});" = false := by kernel_rfl

theorem after_assertion : accepted "var list=[];list.constructor={};list.constructor[Symbol.species]=function(size){Object.defineProperty(this,0,{enumerable:false,value:3,configurable:true,writable:false,});};var out=list.concat(6);verifyProperty(out,\"0\",{writable:true,enumerable:true,configurable:true,value:6});out[0]=2;" = false := by kernel_rfl

theorem extra_assertion : accepted "var Produce=function(size){var buffer=new Array(0);Object.defineProperty(buffer,\"0\",{enumerable:false,value:3,configurable:true,writable:false,});return buffer;};var list=[6,9];list.constructor={};list.constructor[Symbol.species]=Produce;var out=list.slice(1);verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:9});assert(true);" = false := by kernel_rfl

theorem array_conversion : accepted "var Produce=function(size){var buffer=new Array(0);Object.defineProperty(buffer,\"0\",{enumerable:false,value:3,configurable:true,writable:false,});return buffer;};var list=[6,9];list.constructor={};list.constructor[Symbol.species]=Produce;var out=list.slice([1]);verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:9});" = false := by kernel_rfl

theorem unknown_method : accepted "var Produce=function(size){var buffer=new Array(0);Object.defineProperty(buffer,\"0\",{enumerable:false,value:3,configurable:true,writable:false,});return buffer;};var list=[6,9];list.constructor={};list.constructor[Symbol.species]=Produce;var out=list.filter(1);verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:9});" = false := by kernel_rfl

theorem foreign_source : accepted "var Produce=function(size){var buffer=new Array(0);Object.defineProperty(buffer,\"0\",{enumerable:false,value:3,configurable:true,writable:false,});return buffer;};var list=[6,9];list.constructor={};list.constructor[Symbol.species]=Produce;var out=other.slice(1);verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:9});" = false := by kernel_rfl

theorem borrowed_call : accepted "var Produce=function(size){var buffer=new Array(0);Object.defineProperty(buffer,\"0\",{enumerable:false,value:3,configurable:true,writable:false,});return buffer;};var list=[6,9];list.constructor={};list.constructor[Symbol.species]=Produce;var out=Array.prototype.slice.call(list,1);verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:9});" = false := by kernel_rfl

theorem arithmetic : accepted "var Produce=function(size){var buffer=new Array(0);Object.defineProperty(buffer,\"0\",{enumerable:false,value:3,configurable:true,writable:false,});return buffer;};var list=[6,9];list.constructor={};list.constructor[Symbol.species]=Produce;var out=list.slice(1+1);verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:9});" = false := by kernel_rfl

theorem placeholder : accepted "var list=[];list.constructor={};list.constructor[Symbol.species]=function(size){Object.defineProperty(this,0,{enumerable:false,value:3,configurable:true,writable:false,});};var out=list.concat(,6);verifyProperty(out,\"0\",{writable:true,enumerable:true,configurable:true,value:6});" = false := by kernel_rfl

theorem shadow_Array : accepted "var Array=function(size){var buffer=new Array(0);Object.defineProperty(buffer,\"0\",{enumerable:false,value:3,configurable:true,writable:false,});return buffer;};var list=[6,9];list.constructor={};list.constructor[Symbol.species]=Array;var out=list.slice(1);verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:9});" = false := by kernel_rfl

theorem shadow_Object : accepted "var Object=function(size){var buffer=new Array(0);Object.defineProperty(buffer,\"0\",{enumerable:false,value:3,configurable:true,writable:false,});return buffer;};var list=[6,9];list.constructor={};list.constructor[Symbol.species]=Object;var out=list.slice(1);verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:9});" = false := by kernel_rfl

theorem shadow_Symbol : accepted "var Symbol=function(size){var buffer=new Array(0);Object.defineProperty(buffer,\"0\",{enumerable:false,value:3,configurable:true,writable:false,});return buffer;};var list=[6,9];list.constructor={};list.constructor[Symbol.species]=Symbol;var out=list.slice(1);verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:9});" = false := by kernel_rfl

theorem shadow_verifyProperty : accepted "var verifyProperty=function(size){var buffer=new Array(0);Object.defineProperty(buffer,\"0\",{enumerable:false,value:3,configurable:true,writable:false,});return buffer;};var list=[6,9];list.constructor={};list.constructor[Symbol.species]=verifyProperty;var out=list.slice(1);verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:9});" = false := by kernel_rfl

theorem shadow_isWritable : accepted "var isWritable=function(size){var buffer=new Array(0);Object.defineProperty(buffer,\"0\",{enumerable:false,value:3,configurable:true,writable:false,});return buffer;};var list=[6,9];list.constructor={};list.constructor[Symbol.species]=isWritable;var out=list.slice(1);verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:9});" = false := by kernel_rfl

theorem shadow_eval : accepted "var eval=function(size){var buffer=new Array(0);Object.defineProperty(buffer,\"0\",{enumerable:false,value:3,configurable:true,writable:false,});return buffer;};var list=[6,9];list.constructor={};list.constructor[Symbol.species]=eval;var out=list.slice(1);verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:9});" = false := by kernel_rfl

theorem shadow___proto__ : accepted "var __proto__=function(size){var buffer=new Array(0);Object.defineProperty(buffer,\"0\",{enumerable:false,value:3,configurable:true,writable:false,});return buffer;};var list=[6,9];list.constructor={};list.constructor[Symbol.species]=__proto__;var out=list.slice(1);verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:9});" = false := by kernel_rfl

theorem shadow_arguments : accepted "var arguments=function(size){var buffer=new Array(0);Object.defineProperty(buffer,\"0\",{enumerable:false,value:3,configurable:true,writable:false,});return buffer;};var list=[6,9];list.constructor={};list.constructor[Symbol.species]=arguments;var out=list.slice(1);verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:9});" = false := by kernel_rfl

theorem shadow_assert : accepted "var assert=function(size){var buffer=new Array(0);Object.defineProperty(buffer,\"0\",{enumerable:false,value:3,configurable:true,writable:false,});return buffer;};var list=[6,9];list.constructor={};list.constructor[Symbol.species]=assert;var out=list.slice(1);verifyProperty(out,0,{writable:true,enumerable:true,configurable:true,value:9});" = false := by kernel_rfl

end JsProof.Test262.SpeciesEditProperties.Boundary

#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.restricted_return
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.restricted_cr
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.wrong_receiver
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.different_object
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.hidden_key
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.unsupported_index
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.unsupported_observation_key
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.value_expression
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.expected_value_expression
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.incorrect_target
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.result_alias
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.call_expression
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.attribute_default
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.expected_default
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.non_boolean_flag
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.duplicate_field
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.duplicate_expected
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.off_record_getter
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.side_effect
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.unexpected_receiver
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.changed_global
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.restore_property
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.wrong_helper
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.same_formal
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.fresh_alias
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.alias_setup
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.aliased_arg
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.after_assertion
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.extra_assertion
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.array_conversion
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.unknown_method
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.foreign_source
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.borrowed_call
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.arithmetic
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.placeholder
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.shadow_Array
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.shadow_Object
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.shadow_Symbol
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.shadow_verifyProperty
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.shadow_isWritable
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.shadow_eval
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.shadow___proto__
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.shadow_arguments
#print axioms JsProof.Test262.SpeciesEditProperties.Boundary.shadow_assert
