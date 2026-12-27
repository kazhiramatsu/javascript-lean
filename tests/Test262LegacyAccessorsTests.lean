import Test262LegacyAccessorsFacts
import Test262Reflexivity

/-!
Small source controls for argument evaluation, partial descriptors,
error origins, method metadata and the mandatory helper boundary.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.LegacyAccessors
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Legacy.lookup
#print axioms JsProof.Objects.Legacy.run
#print axioms JsProof.Objects.Legacy.Lookup.run
#print axioms JsProof.Objects.Legacy.lookup_iff
#print axioms JsProof.Objects.Legacy.Lookup.unique
#print axioms JsProof.Objects.Legacy.data_stops
#print axioms JsProof.Objects.Legacy.counterpart_stops
#print axioms JsProof.Objects.Legacy.apply_iff
#print axioms JsProof.Objects.Legacy.Executes.run
#print axioms JsProof.Objects.Legacy.run_iff
#print axioms JsProof.Objects.Legacy.determinism
#print axioms JsProof.Objects.Legacy.nullish
#print axioms JsProof.Objects.Legacy.not_callable
#print axioms JsProof.Objects.Legacy.key_before_lookup
#print axioms JsProof.Objects.Legacy.ordinary_lookup
#print axioms JsProof.Objects.Legacy.ordinary_result
#print axioms JsProof.Objects.Legacy.valid
#print axioms JsProof.Objects.Legacy.fresh_fields
#print axioms JsProof.Objects.Legacy.keep_setter
#print axioms JsProof.Objects.Legacy.keep_getter
#print axioms JsProof.Objects.Legacy.own_iff
#print axioms JsProof.Objects.Legacy.definition
#print axioms JsProof.Objects.Legacy.fresh
#print axioms JsProof.Objects.Legacy.replaced
#print axioms JsProof.Objects.Legacy.rejects
#print axioms JsProof.Objects.Legacy.fixed
#print axioms JsProof.Objects.Legacy.closed
#print axioms JsProof.Objects.Legacy.own_forward
#print axioms JsProof.Objects.Legacy.own_throw
#print axioms JsProof.Objects.Legacy.parent_forward
#print axioms JsProof.Objects.Legacy.parent_throw
#print axioms JsProof.Objects.Legacy.define_forward
#print axioms JsProof.Objects.Legacy.define_throw
#print axioms JsProof.Test262.LegacyAccessors.lexAll
#print axioms JsProof.Test262.LegacyAccessors.parse
#print axioms JsProof.Test262.LegacyAccessors.evaluate
#print axioms JsProof.Test262.LegacyAccessors.run
#print axioms JsProof.Test262.LegacyAccessors.Program.check
#print axioms JsProof.Test262.LegacyAccessors.converted
#print axioms JsProof.Test262.LegacyAccessors.thrown_key
#print axioms JsProof.Test262.LegacyAccessors.inputs_iff
#print axioms JsProof.Test262.LegacyAccessors.call_iff
#print axioms JsProof.Test262.LegacyAccessors.term_iff
#print axioms JsProof.Test262.LegacyAccessors.invocation_origin
#print axioms JsProof.Test262.LegacyAccessors.verify_iff
#print axioms JsProof.Test262.LegacyAccessors.matches_iff
#print axioms JsProof.Test262.LegacyAccessors.unsupported_error
#print axioms JsProof.Test262.LegacyAccessors.phase_iff
#print axioms JsProof.Test262.LegacyAccessors.step_iff
#print axioms JsProof.Test262.LegacyAccessors.present
#print axioms JsProof.Test262.LegacyAccessors.metadata_iff
#print axioms JsProof.Test262.LegacyAccessors.process_iff
#print axioms JsProof.Test262.LegacyAccessors.prepare_iff
#print axioms JsProof.Test262.LegacyAccessors.execute_iff
#print axioms JsProof.Test262.LegacyAccessors.run_iff
#print axioms JsProof.Test262.LegacyAccessors.Ran.unique
#print axioms JsProof.Test262.LegacyAccessors.Ran.focus
#print axioms JsProof.Test262.LegacyAccessors.check_iff
#print axioms JsProof.Test262.LegacyAccessors.pass
#print axioms JsProof.Test262.LegacyAccessors.Program.Success.calls
#print axioms JsProof.Test262.LegacyAccessors.fresh_global
#print axioms JsProof.Test262.LegacyAccessors.assigned
#print axioms JsProof.Test262.LegacyAccessors.nullish_receiver
#print axioms JsProof.Test262.LegacyAccessors.bad_argument
#print axioms JsProof.Test262.LegacyAccessors.early_state
#print axioms JsProof.Test262.LegacyAccessors.getter_descriptor
#print axioms JsProof.Test262.LegacyAccessors.setter_descriptor
#print axioms JsProof.Test262.LegacyAccessors.proxy_arguments

namespace Tests

def accepts (helper : Bool) (src : String) : Bool :=
  match lexAll src with
  | .error _ => false
  | .ok ts => (parse ts).any (Program.check helper)

example : accepts false "var __lookupGetter__=Object.prototype.__lookupGetter__;var hits=0;var k={toString:function(){hits+=1}};assert.throws(TypeError,function(){__lookupGetter__.call(null,k)});assert.sameValue(hits,0);" = true := by kernel_rfl
example : accepts false "var v={};var c=0;var k={toString:function(){c+=1}};var g=function(){};v.__defineGetter__(k,g);assert.sameValue(c,1);assert.sameValue(v.__lookupGetter__(\"undefined\"),g);" = true := by kernel_rfl
example : accepts false "var v=Object.preventExtensions({x:0});var s=function(){};v.__defineSetter__('x',s);assert.sameValue(v.__lookupSetter__('x'),s);assert.throws(TypeError,function(){v.__defineSetter__('y',s)});" = true := by kernel_rfl
example : accepts false "var p={};var s=function(){throw new Test262Error()};p.__defineSetter__('x',s);var v=Object.create(p,{x:{get:s}});assert.sameValue(v.__lookupSetter__('x'),undefined);assert.sameValue(v.__lookupGetter__('x'),s);" = true := by kernel_rfl
example : accepts false "var v=new Proxy({},{defineProperty:function(){throw new Test262Error()}});assert.throws(Test262Error,function(){v.__defineGetter__('x',function(){})});" = true := by kernel_rfl
example : accepts true "verifyProperty(Object.prototype.__lookupSetter__,'length',{enumerable:false,writable:false,configurable:true,value:1});" = true := by kernel_rfl
example : accepts false "var v={};var k={toString:function(){throw new Test262Error()}};assert.throws(TypeError,function(){v.__lookupGetter__(k)});" = false := by kernel_rfl
example : accepts false "var v={};v.__defineGetter__('x',function(){});assert.sameValue(v.__lookupGetter__('x'),undefined);" = false := by kernel_rfl
example : accepts false "var v=new Proxy({},{getPrototypeOf:function(){throw/*\n*/new Test262Error()}});assert.throws(Test262Error,function(){v.__lookupGetter__('x')});" = false := by kernel_rfl
example : accepts false "verifyProperty(Object.prototype.__defineGetter__,'length',{enumerable:false,writable:false,configurable:true,value:2});" = false := by kernel_rfl
example : accepts true "verifyProperty(Object.prototype.__defineGetter__,'length',{enumerable:false,writable:false,configurable:true,value:1});" = false := by kernel_rfl

end Tests
end JsProof.Test262.LegacyAccessors
