import Test262SpeciesEdit
import Test262Reflexivity

/-! Well-formed scripts that leave the supported execution domain. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SpeciesEdits.Unsupported

private def checked (cross : Bool) (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse cross ts with
    | some ss => some (check cross ss)
    | none => none
  | .error _ => none

theorem missing_receiver : checked false r#"var a=[1,2];a.constructor={};a.constructor[Symbol.species]=null;var result=missing.slice(0,2);assert.sameValue(result[1],2);"# = some false := by kernel_rfl

theorem missing_argument : checked false r#"var a=[1,2];a.constructor={};a.constructor[Symbol.species]=null;var result=a.slice(unknown,2);assert.sameValue(result[1],2);"# = some false := by kernel_rfl

theorem missing_post : checked false r#"var a=[1,2];a.constructor={};a.constructor[Symbol.species]=null;var result=a.slice(0,2);assert.sameValue(missing[1],2);"# = some false := by kernel_rfl

theorem unbound_constructor : checked false r#"var a=[1,2];a.constructor={};a.constructor[Symbol.species]=unknown;var result=a.slice(0,2);assert.sameValue(result[1],2);"# = some false := by kernel_rfl

theorem unbound_target : checked false r#"var a=[1,2];a.constructor={};unbound.constructor[Symbol.species]=null;var result=a.slice(0,2);assert.sameValue(result[1],2);"# = some false := by kernel_rfl

theorem wrong_result_name : checked false r#"var a=[1,2];a.constructor={};a.constructor[Symbol.species]=null;result=a.slice(0,2);assert.sameValue(result[1],2);"# = some false := by kernel_rfl

theorem redeclare : checked false r#"var a=[1,2];a.constructor={};a.constructor[Symbol.species]=null;var a=a.slice(0,2);assert.sameValue(result[1],2);"# = some false := by kernel_rfl

theorem conversion_object : checked false r#"var a=[1,2];a.constructor={};a.constructor[Symbol.species]=null;var result=a.slice([],2);assert.sameValue(result[1],2);"# = some false := by kernel_rfl

theorem getter_conversion : checked false r#"var a=[1,2];a.constructor={};a.constructor[Symbol.species]=null;var result=a.slice(a,2);assert.sameValue(result[1],2);"# = some false := by kernel_rfl

theorem revoked_direct : checked false r#"var a=[1,2];a.constructor={};a.constructor[Symbol.species]=null;var cap=Proxy.revocable([],{});cap.revoke();var result=cap.proxy.slice();assert.sameValue(result[1],2);"# = some false := by kernel_rfl

theorem wrong_revoker : checked false r#"var a=[1,2];a.constructor={};a.constructor[Symbol.species]=null;a.revoke();var result=a.slice(0,2);assert.sameValue(result[1],2);"# = some false := by kernel_rfl

theorem not_an_array : checked false r#"var a={length:2};a.constructor={};a.constructor[Symbol.species]=null;var result=a.slice(0,2);assert.sameValue(result[1],2);"# = some false := by kernel_rfl

theorem wrong_instance : checked false r#"var a=[1,2];a.constructor={};a.constructor[Symbol.species]=[];var result=a.slice(0,2);assert.sameValue(result[1],2);"# = some false := by kernel_rfl

theorem too_expensive : checked false r#"var a=[1,2];a.constructor={};a.constructor[Symbol.species]=null;var like={length:10000};var result=Array.prototype.slice.call(like);assert.sameValue(result[1],2);"# = some false := by kernel_rfl

theorem null_ctor : checked false r#"var a=[1,2];a.constructor=null;var result=a.slice(0,2);assert.sameValue(result[1],2);"# = some false := by kernel_rfl

theorem unsupported_binding : checked false r#"var a=[1,2];a.constructor={};a.constructor[Symbol.species]=function(){total+=1;};var result=a.slice(0,2);assert.sameValue(result[1],2);"# = some false := by kernel_rfl

theorem proxy_constructor_type_error : checked false r#"var Maker=function(){};var proxy=new Proxy(new Proxy(Maker,{}),{});var arr=[];arr.constructor={};arr.constructor[Symbol.species]=proxy;assert.throws(TypeError,function(){arr.slice();});"# = some false := by kernel_rfl

theorem foreign_proxy_constructor : checked true r#"var Maker=$262.createRealm().global.Array;var proxy=new Proxy(new Proxy(Maker,{}),{});var arr=[];arr.constructor={};arr.constructor[Symbol.species]=proxy;assert.throws(TypeError,function(){arr.slice();});"# = some false := by kernel_rfl

end JsProof.Test262.SpeciesEdits.Unsupported

#print axioms JsProof.Test262.SpeciesEdits.Unsupported.missing_receiver
#print axioms JsProof.Test262.SpeciesEdits.Unsupported.missing_argument
#print axioms JsProof.Test262.SpeciesEdits.Unsupported.missing_post
#print axioms JsProof.Test262.SpeciesEdits.Unsupported.unbound_constructor
#print axioms JsProof.Test262.SpeciesEdits.Unsupported.unbound_target
#print axioms JsProof.Test262.SpeciesEdits.Unsupported.wrong_result_name
#print axioms JsProof.Test262.SpeciesEdits.Unsupported.redeclare
#print axioms JsProof.Test262.SpeciesEdits.Unsupported.conversion_object
#print axioms JsProof.Test262.SpeciesEdits.Unsupported.getter_conversion
#print axioms JsProof.Test262.SpeciesEdits.Unsupported.revoked_direct
#print axioms JsProof.Test262.SpeciesEdits.Unsupported.wrong_revoker
#print axioms JsProof.Test262.SpeciesEdits.Unsupported.not_an_array
#print axioms JsProof.Test262.SpeciesEdits.Unsupported.wrong_instance
#print axioms JsProof.Test262.SpeciesEdits.Unsupported.too_expensive
#print axioms JsProof.Test262.SpeciesEdits.Unsupported.null_ctor
#print axioms JsProof.Test262.SpeciesEdits.Unsupported.unsupported_binding
#print axioms JsProof.Test262.SpeciesEdits.Unsupported.proxy_constructor_type_error
#print axioms JsProof.Test262.SpeciesEdits.Unsupported.foreign_proxy_constructor
