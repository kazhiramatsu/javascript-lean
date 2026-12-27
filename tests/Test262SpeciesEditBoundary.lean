import Test262SpeciesEdit
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.SpeciesEdits.Boundary

private def accepted (cross : Bool) (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse cross ts).isSome
  | .error _ => false

theorem shadow_ctor : accepted false "var Array=[];var a=[1,2];a.constructor={};a.constructor[Symbol.species]=null;var result=a.slice(0,2);assert.sameValue(result[1],2);" = false := by kernel_rfl

theorem shadow_proxy : accepted false "var Proxy=[];var a=[1,2];a.constructor={};a.constructor[Symbol.species]=null;var result=a.slice(0,2);assert.sameValue(result[1],2);" = false := by kernel_rfl

theorem shadow_proto : accepted false "var Object=[];var a=[1,2];a.constructor={};a.constructor[Symbol.species]=null;var result=a.slice(0,2);assert.sameValue(result[1],2);" = false := by kernel_rfl

theorem shadow_symbol : accepted false "var Symbol=[];var a=[1,2];a.constructor={};a.constructor[Symbol.species]=null;var result=a.slice(0,2);assert.sameValue(result[1],2);" = false := by kernel_rfl

theorem shadow_assert : accepted false "var assert=[];var a=[1,2];a.constructor={};a.constructor[Symbol.species]=null;var result=a.slice(0,2);assert.sameValue(result[1],2);" = false := by kernel_rfl

theorem shadow_arguments : accepted false "var arguments=[];var a=[1,2];a.constructor={};a.constructor[Symbol.species]=null;var result=a.slice(0,2);assert.sameValue(result[1],2);" = false := by kernel_rfl

theorem name_reserved : accepted false "var class=[];var a=[1,2];a.constructor={};a.constructor[Symbol.species]=null;var result=a.slice(0,2);assert.sameValue(result[1],2);" = false := by kernel_rfl

theorem unsafe_index : accepted false "var a=[1,2];a.constructor={};a.constructor[Symbol.species]=null;var result=a.slice(0,2);assert.sameValue(result[9007199254740992],2);" = false := by kernel_rfl

theorem computed_index : accepted false "var a=[1,2];a.constructor={};a.constructor[Symbol.species]=null;var result=a.slice(0,2);assert.sameValue(result[0+1],2);" = false := by kernel_rfl

theorem unverified_side_effect : accepted false "var a=[1,2];a.constructor={};a.constructor[Symbol.species]=null;var result=a.slice(foo(),2);assert.sameValue(result[1],2);" = false := by kernel_rfl

theorem hidden_comma : accepted false "var a=[1,2];a.constructor={};a.constructor[Symbol.species]=null;var result=a.slice((0,0),2);assert.sameValue(result[1],2);" = false := by kernel_rfl

theorem elision : accepted false "var a=[1,2];a.constructor={};a.constructor[Symbol.species]=null;var result=a.slice(,2);assert.sameValue(result[1],2);" = false := by kernel_rfl

theorem unexpected_receiver : accepted false "var a=[1,2];a.constructor={};a.constructor[Symbol.species]=null;var result=Array.slice(0,2);assert.sameValue(result[1],2);" = false := by kernel_rfl

theorem wrong_static : accepted false "var a=[1,2];a.constructor={};a.constructor[Symbol.species]=null;var result=Array.prototype.slice(0,2);assert.sameValue(result[1],2);" = false := by kernel_rfl

theorem not_a_method : accepted false "var a=[1,2];a.constructor={};a.constructor[Symbol.species]=null;var result=a.substr(0,2);assert.sameValue(result[1],2);" = false := by kernel_rfl

theorem nested_reference : accepted false "var a=[1,2];a.constructor={};a.constructor[Symbol.species]=null;var result=a.constructor.slice(0,2);assert.sameValue(result[1],2);" = false := by kernel_rfl

theorem constructor_shadow : accepted false "var a=[1,2];a.constructor={};a.constructor[Symbol.species]=null;var result=a.constructor.call(0,2);assert.sameValue(result[1],2);" = false := by kernel_rfl

theorem misnamed_helper : accepted false "var a=[1,2];a.constructor={};a.constructor[Symbol.species]=null;var result=a.slice(0,2);assert.notSameValue(result[1],2);" = false := by kernel_rfl

theorem trailing_effect : accepted false "var a=[1,2];a.constructor={};a.constructor[Symbol.species]=null;var result=a.slice(0,2);assert.sameValue(result[1],2);alert(1);" = false := by kernel_rfl

theorem trailing_separator : accepted false "var a=[1,2];a.constructor={};a.constructor[Symbol.species]=null;var result=a.slice(0,2);assert.sameValue(result[1],2);;" = false := by kernel_rfl

theorem dynamic_message : accepted false "var a=[1,2];a.constructor={};a.constructor[Symbol.species]=null;var result=a.slice(0,2);assert.sameValue(result[1],2,read());" = false := by kernel_rfl

theorem no_observation : accepted false "var a=[1,2];a.constructor={};a.constructor[Symbol.species]=null;var result=a.slice(0,2);" = false := by kernel_rfl

theorem no_invoke : accepted false "var a=[1,2];a.constructor={};a.constructor[Symbol.species]=null;var result=[];assert.sameValue(result[1],2);" = false := by kernel_rfl

theorem no_species : accepted false "var a=[1,2];var result=a.slice(0,2);assert.sameValue(result[1],2);" = false := by kernel_rfl

theorem substitute_sort : accepted false "var a=[1,2];a.constructor={};a.constructor[Symbol.species]=null;var result=a.sort();assert.sameValue(result[1],2);" = false := by kernel_rfl

theorem callback : accepted false "var a=[1,2];a.constructor={};a.constructor[Symbol.species]=null;var result=a.map(function(x){return x;});assert.sameValue(result[1],2);" = false := by kernel_rfl

theorem rename_key : accepted false "var a=[1,2];a.constructor={};a.constructor[Symbol.iterator]=null;var result=a.slice(0,2);assert.sameValue(result[1],2);" = false := by kernel_rfl

theorem change_form : accepted false "var a=[1,2];a.constructor={};a.constructor['Symbol.species']=null;var result=a.slice(0,2);assert.sameValue(result[1],2);" = false := by kernel_rfl

theorem trap : accepted false "var x=new Proxy(new Proxy(a,{}),{get:read});var a=[1,2];a.constructor={};a.constructor[Symbol.species]=null;var result=a.slice(0,2);assert.sameValue(result[1],2);" = false := by kernel_rfl

theorem restricted_throw : accepted false "var a=[1,2];a.constructor={};a.constructor[Symbol.species]=function(){throw\nnew Test262Error();};var result=a.slice(0,2);assert.sameValue(result[1],2);" = false := by kernel_rfl

theorem restricted_return : accepted false "var a=[1,2];a.constructor={};a.constructor[Symbol.species]=function(){return\rtrue;};var result=a.slice(0,2);assert.sameValue(result[1],2);" = false := by kernel_rfl

theorem separate_hash : accepted false "var a=[1,2];a.constructor={};a.constructor[Symbol.species]=function(){return\r\ntrue;};var result=a.slice(0,2);assert.sameValue(result[1],2);" = false := by kernel_rfl

theorem constructor_parameter : accepted false "var a=[1,2];a.constructor={};a.constructor[Symbol.species]=function(Array){};var result=a.slice(0,2);assert.sameValue(result[1],2);" = false := by kernel_rfl

theorem nonempty_ctor : accepted false "var a=[1,2];a.constructor={};a.constructor[Symbol.species]=function(size){size+=1;};var result=a.slice(0,2);assert.sameValue(result[1],2);" = false := by kernel_rfl

theorem bad_shadow : accepted false "var a=[1,2];a.constructor={};a.constructor[Symbol.species]=function(Object){Object.preventExtensions(this);};var result=a.slice(0,2);assert.sameValue(result[1],2);" = false := by kernel_rfl

theorem hostless_realm : accepted true "var a=[1,2];a.constructor={};a.constructor[Symbol.species]=null;var result=a.slice(0,2);assert.sameValue(result[1],2);" = false := by kernel_rfl

theorem undeclared_realm : accepted false "var other=$262.createRealm().global.Array;var a=[1,2];a.constructor={};a.constructor[Symbol.species]=null;var result=a.slice(0,2);assert.sameValue(result[1],2);" = false := by kernel_rfl

theorem two_realms : accepted true "var other=$262.createRealm().global.Array;var second=$262.createRealm().global.Array;var a=[1,2];a.constructor={};a.constructor[Symbol.species]=null;var result=a.slice(0,2);assert.sameValue(result[1],2);" = false := by kernel_rfl

end JsProof.Test262.SpeciesEdits.Boundary

#print axioms JsProof.Test262.SpeciesEdits.Boundary.shadow_ctor
#print axioms JsProof.Test262.SpeciesEdits.Boundary.shadow_proxy
#print axioms JsProof.Test262.SpeciesEdits.Boundary.shadow_proto
#print axioms JsProof.Test262.SpeciesEdits.Boundary.shadow_symbol
#print axioms JsProof.Test262.SpeciesEdits.Boundary.shadow_assert
#print axioms JsProof.Test262.SpeciesEdits.Boundary.shadow_arguments
#print axioms JsProof.Test262.SpeciesEdits.Boundary.name_reserved
#print axioms JsProof.Test262.SpeciesEdits.Boundary.unsafe_index
#print axioms JsProof.Test262.SpeciesEdits.Boundary.computed_index
#print axioms JsProof.Test262.SpeciesEdits.Boundary.unverified_side_effect
#print axioms JsProof.Test262.SpeciesEdits.Boundary.hidden_comma
#print axioms JsProof.Test262.SpeciesEdits.Boundary.elision
#print axioms JsProof.Test262.SpeciesEdits.Boundary.unexpected_receiver
#print axioms JsProof.Test262.SpeciesEdits.Boundary.wrong_static
#print axioms JsProof.Test262.SpeciesEdits.Boundary.not_a_method
#print axioms JsProof.Test262.SpeciesEdits.Boundary.nested_reference
#print axioms JsProof.Test262.SpeciesEdits.Boundary.constructor_shadow
#print axioms JsProof.Test262.SpeciesEdits.Boundary.misnamed_helper
#print axioms JsProof.Test262.SpeciesEdits.Boundary.trailing_effect
#print axioms JsProof.Test262.SpeciesEdits.Boundary.trailing_separator
#print axioms JsProof.Test262.SpeciesEdits.Boundary.dynamic_message
#print axioms JsProof.Test262.SpeciesEdits.Boundary.no_observation
#print axioms JsProof.Test262.SpeciesEdits.Boundary.no_invoke
#print axioms JsProof.Test262.SpeciesEdits.Boundary.no_species
#print axioms JsProof.Test262.SpeciesEdits.Boundary.substitute_sort
#print axioms JsProof.Test262.SpeciesEdits.Boundary.callback
#print axioms JsProof.Test262.SpeciesEdits.Boundary.rename_key
#print axioms JsProof.Test262.SpeciesEdits.Boundary.change_form
#print axioms JsProof.Test262.SpeciesEdits.Boundary.trap
#print axioms JsProof.Test262.SpeciesEdits.Boundary.restricted_throw
#print axioms JsProof.Test262.SpeciesEdits.Boundary.restricted_return
#print axioms JsProof.Test262.SpeciesEdits.Boundary.separate_hash
#print axioms JsProof.Test262.SpeciesEdits.Boundary.constructor_parameter
#print axioms JsProof.Test262.SpeciesEdits.Boundary.nonempty_ctor
#print axioms JsProof.Test262.SpeciesEdits.Boundary.bad_shadow
#print axioms JsProof.Test262.SpeciesEdits.Boundary.hostless_realm
#print axioms JsProof.Test262.SpeciesEdits.Boundary.undeclared_realm
#print axioms JsProof.Test262.SpeciesEdits.Boundary.two_realms
