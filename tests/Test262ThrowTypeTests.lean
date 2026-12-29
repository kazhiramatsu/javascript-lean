import Test262ThrowTypeFacts
import Test262Reflexivity

/-!
Synthetic scripts only. The first boolean checks the shared layout.
The second checks a genuine first mismatch in the split layout.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ThrowType
open Values Objects

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ThrowType.lexAll
#print axioms JsProof.Test262.ThrowType.parse
#print axioms JsProof.Test262.ThrowType.addRestricted
#print axioms JsProof.Test262.ThrowType.accessor
#print axioms JsProof.Test262.ThrowType.verify
#print axioms JsProof.Test262.ThrowType.snapshot
#print axioms JsProof.Test262.ThrowType.trial
#print axioms JsProof.Test262.ThrowType.step
#print axioms JsProof.Test262.ThrowType.execute
#print axioms JsProof.Test262.ThrowType.Program.run
#print axioms JsProof.Test262.ThrowType.Program.check
#print axioms JsProof.Test262.ThrowType.Program.diagnostic
#print axioms JsProof.Test262.ThrowType.Pass
#print axioms JsProof.Test262.ThrowType.SplitFails
#print axioms JsProof.Test262.ThrowType.unpack
#print axioms JsProof.Test262.ThrowType.repack
#print axioms JsProof.Test262.ThrowType.guarded
#print axioms JsProof.Test262.ThrowType.trust
#print axioms JsProof.Test262.ThrowType.installed
#print axioms JsProof.Test262.ThrowType.picked
#print axioms JsProof.Test262.ThrowType.shared
#print axioms JsProof.Test262.ThrowType.distinct_layout
#print axioms JsProof.Test262.ThrowType.add_fresh
#print axioms JsProof.Test262.ThrowType.initialized
#print axioms JsProof.Test262.ThrowType.callee_getter
#print axioms JsProof.Test262.ThrowType.same_realm
#print axioms JsProof.Test262.ThrowType.no_match
#print axioms JsProof.Test262.ThrowType.registry_projection
#print axioms JsProof.Test262.ThrowType.initial_slots
#print axioms JsProof.Test262.ThrowType.standard_slot
#print axioms JsProof.Test262.ThrowType.strict_actuals
#print axioms JsProof.Test262.ThrowType.sloppy_actuals
#print axioms JsProof.Test262.ThrowType.getter
#print axioms JsProof.Test262.ThrowType.setter
#print axioms JsProof.Test262.ThrowType.attempt_iff
#print axioms JsProof.Test262.ThrowType.not_enumerated
#print axioms JsProof.Test262.ThrowType.checked_delete
#print axioms JsProof.Test262.ThrowType.restored
#print axioms JsProof.Test262.ThrowType.preserved
#print axioms JsProof.Test262.ThrowType.deleted
#print axioms JsProof.Test262.ThrowType.compared_iff
#print axioms JsProof.Test262.ThrowType.step_iff
#print axioms JsProof.Test262.ThrowType.holds_iff
#print axioms JsProof.Test262.ThrowType.execute_iff
#print axioms JsProof.Test262.ThrowType.Ran.unique
#print axioms JsProof.Test262.ThrowType.valid_cons
#print axioms JsProof.Test262.ThrowType.Ran.accounted
#print axioms JsProof.Test262.ThrowType.registry_admissible
#print axioms JsProof.Test262.ThrowType.both_iff
#print axioms JsProof.Test262.ThrowType.check_iff
#print axioms JsProof.Test262.ThrowType.diagnostic_iff
#print axioms JsProof.Test262.ThrowType.pass
#print axioms JsProof.Test262.ThrowType.split_fails
#print axioms JsProof.Test262.ThrowType.Step.comparison
#print axioms JsProof.Test262.ThrowType.Ran.first
#print axioms JsProof.Test262.ThrowType.at_position
#print axioms JsProof.Test262.ThrowType.receiver_read
#print axioms JsProof.Test262.ThrowType.receiver_write
#print axioms JsProof.Test262.ThrowType.hidden_and_restored

#print axioms JsProof.Test262.ThrowType.Read.declaration
#print axioms JsProof.Test262.ThrowType.Read.unmapped
#print axioms JsProof.Test262.ThrowType.unmapped_step
#print axioms JsProof.Test262.ThrowType.split_position

namespace Tests

def checks (helper : Bool) (s : String) : Bool × Bool :=
  match lexAll s with
  | .error _ => (false,false)
  | .ok ts =>
    match parse ts with
    | none => (false,false)
    | some p => (p.check helper,p.diagnostic helper)

-- agreement
example : checks false "const first=Object.getOwnPropertyDescriptor(Function.prototype,'caller');assert.sameValue(typeof first.get,'function');" = (true,false) := by kernel_rfl
example : checks true "const first=Object.getOwnPropertyDescriptor(Function.prototype,'caller');verifyProperty(Function.prototype,'caller',{enumerable:false,configurable:true},{restore:true});assert.sameValue(first.get,first.get);" = (true,false) := by kernel_rfl
example : checks false "const second=Object.getOwnPropertyDescriptor(Function.prototype,'arguments');assert.sameValue(second.set,second.set);" = (true,false) := by kernel_rfl
example : checks false "assert.throws(TypeError,function(){return Function.prototype.caller;});assert.throws(TypeError,function target(){Function.prototype.arguments=target;});assert.throws(TypeError,function(){Function.prototype.caller=arguments;});" = (true,false) := by kernel_rfl
example : checks true "verifyProperty(Function.prototype,'caller',{enumerable:false,configurable:true},{restore:true});assert.throws(TypeError,function(){return Function.prototype.caller;});" = (true,false) := by kernel_rfl
example : checks true "verifyProperty(Function.prototype,'caller',{enumerable:false,configurable:true},{restore:false});assert.throws(TypeError,function target(){Function.prototype.arguments=target;});" = (true,false) := by kernel_rfl
example : checks true "const first=Object.getOwnPropertyDescriptor(Function.prototype,'caller');verifyProperty(Function.prototype,'caller',{enumerable:false,configurable:true},{restore:true});const third=Object.getOwnPropertyDescriptor(Function.prototype,'caller');assert.sameValue(first.get,third.get);" = (true,false) := by kernel_rfl
-- split
example : checks false "const first=Object.getOwnPropertyDescriptor(Function.prototype,'caller');const second=Object.getOwnPropertyDescriptor(Function.prototype,'arguments');assert.sameValue(first.set,second.get);" = (true,true) := by kernel_rfl
example : checks true "const first=Object.getOwnPropertyDescriptor(Function.prototype,'caller');verifyProperty(Function.prototype,'caller',{enumerable:false,configurable:true},{restore:true});assert.sameValue(first.get,first.set);" = (true,true) := by kernel_rfl
example : checks false "const second=Object.getOwnPropertyDescriptor(Function.prototype,'arguments');assert.sameValue(second.set,second.get);" = (true,true) := by kernel_rfl
example : checks false "const second=Object.getOwnPropertyDescriptor(Function.prototype,'arguments');const first=Object.getOwnPropertyDescriptor(Function.prototype,'caller');assert.sameValue(second.get,first.get);" = (true,true) := by kernel_rfl
example : checks true "const first=Object.getOwnPropertyDescriptor(Function.prototype,'caller');var intrinsic;WellKnownIntrinsicObjects.forEach(function(item){if(item.name===\"%ThrowTypeError%\"){intrinsic=item.value;}});if(intrinsic){assert.sameValue(intrinsic,first.set);}assert.sameValue(first.get,first.set);" = (true,true) := by kernel_rfl
-- conditional
example : checks true "const first=Object.getOwnPropertyDescriptor(Function.prototype,'caller');var intrinsic;WellKnownIntrinsicObjects.forEach(function(item){if(item.name===\"%ThrowTypeError%\"){intrinsic=item.value;}});if(intrinsic){assert.sameValue(first.get,intrinsic);}assert.sameValue(typeof first.get,\"function\");" = (true,false) := by kernel_rfl
-- mismatch
example : checks false "const first=Object.getOwnPropertyDescriptor(Function.prototype,'caller');assert.sameValue(typeof first.get,\"object\");" = (false,true) := by kernel_rfl
example : checks false "const second=Object.getOwnPropertyDescriptor(Function.prototype,'arguments');assert.sameValue(second.get,\"arguments\");" = (false,true) := by kernel_rfl
example : checks false "const first=Object.getOwnPropertyDescriptor(Function.prototype,'caller');assert.sameValue(first.set,\"function\");" = (false,true) := by kernel_rfl
-- unsupported
example : checks false "const first=Object.getOwnPropertyDescriptor(Function.prototype,'caller');assert.sameValue(first.other,first.other);" = (false,false) := by kernel_rfl
example : checks false "const first=Object.getOwnPropertyDescriptor(Function.prototype,'caller');assert.sameValue(second.get,second.get);" = (false,false) := by kernel_rfl
example : checks true "verifyProperty(Function.prototype,'caller',{enumerable:true,configurable:true},{restore:true});" = (false,false) := by kernel_rfl
example : checks true "verifyProperty(Function.prototype,'caller',{enumerable:false,configurable:false},{restore:true});" = (false,false) := by kernel_rfl
example : checks true "verifyProperty(Function.prototype,'caller',{enumerable:false,configurable:true},{restore:false});assert.throws(TypeError,function(){return Function.prototype.caller;});" = (false,false) := by kernel_rfl
example : checks false "const first=Object.getOwnPropertyDescriptor(Function.prototype,'caller');const first=Object.getOwnPropertyDescriptor(Function.prototype,'caller');assert.sameValue(first.get,first.get);" = (false,false) := by kernel_rfl
example : checks false "const first=Object.getOwnPropertyDescriptor(Function.prototype,'length');assert.sameValue(typeof first.get,\"function\");" = (false,false) := by kernel_rfl
example : checks true "var intrinsic;WellKnownIntrinsicObjects.forEach(function(item){if(item.name===\"%ThrowTypeError%\"){intrinsic=other.value;}});assert.throws(TypeError,function(){return Function.prototype.caller;});" = (false,false) := by kernel_rfl
example : checks true "var intrinsic;WellKnownIntrinsicObjects.forEach(function(item){if(other.name===\"%ThrowTypeError%\"){intrinsic=item.value;}});assert.throws(TypeError,function(){return Function.prototype.caller;});" = (false,false) := by kernel_rfl
example : checks true "var intrinsic;WellKnownIntrinsicObjects.forEach(function(item){if(item.name===\"%TypeError%\"){intrinsic=item.value;}});assert.throws(TypeError,function(){return Function.prototype.caller;});" = (false,false) := by kernel_rfl
example : checks true "var intrinsic;WellKnownIntrinsicObjects.forEach(function(intrinsic){if(intrinsic.name===\"%ThrowTypeError%\"){intrinsic=intrinsic.value;}});assert.throws(TypeError,function(){return Function.prototype.caller;});" = (false,false) := by kernel_rfl
example : checks false "assert.throws(TypeError,function(){return/*\n*/Function.prototype.caller;});" = (false,false) := by kernel_rfl
example : checks false "assert.throws(TypeError,function target(){Function.prototype.arguments=other;});" = (false,false) := by kernel_rfl
example : checks false "assert.throws(TypeError,function Function(){Function.prototype.arguments=target;});" = (false,false) := by kernel_rfl
example : checks false "assert.throws(ReferenceError,function(){return Function.prototype.caller;});" = (false,false) := by kernel_rfl
example : checks false "assert.throws(TypeError,function(){return Function.prototype.caller;});void 0;" = (false,false) := by kernel_rfl
example : checks true "const WellKnownIntrinsicObjects=Object.getOwnPropertyDescriptor(Function.prototype,'caller');assert.throws(TypeError,function(){return Function.prototype.caller;});" = (false,false) := by kernel_rfl
example : checks false "const Object=Object.getOwnPropertyDescriptor(Function.prototype,'caller');assert.throws(TypeError,function(){return Function.prototype.caller;});" = (false,false) := by kernel_rfl
example : checks false "" = (false,false) := by kernel_rfl
example : checks false "verifyProperty(Function.prototype,'caller',{enumerable:false,configurable:true},{restore:true});" = (false,false) := by kernel_rfl
example : checks false "var intrinsic;WellKnownIntrinsicObjects.forEach(function(item){if(item.name===\"%ThrowTypeError%\"){intrinsic=item.value;}});assert.throws(TypeError,function(){return Function.prototype.caller;});" = (false,false) := by kernel_rfl

-- A strict IIFE obtains %ThrowTypeError% without a harness registry.
def direct := "var fixed=Object.getOwnPropertyDescriptor(function(){'use strict';return arguments;}(),'callee').get;"
def captured := "var slots=Object.getOwnPropertyDescriptor(Function.prototype,'arguments');"

example : checks false (direct ++ captured ++ "assert.sameValue(fixed,slots.get);") = (true,true) := by kernel_rfl
example : checks false (direct ++ captured ++ "assert.sameValue(fixed,slots.set);") = (true,true) := by kernel_rfl
example : checks false (direct ++ "assert.sameValue(fixed,fixed);") = (true,false) := by kernel_rfl
example : checks false (direct ++ captured ++ "assert.sameValue(fixed,other.set);") = (false,false) := by kernel_rfl
example : checks false (direct ++ direct ++ "assert.sameValue(fixed,fixed);") = (false,false) := by kernel_rfl
example : checks false "var f=Object.getOwnPropertyDescriptor(function(){'use strict';return\narguments;}(),'callee').get;assert.sameValue(f,f);" = (false,false) := by kernel_rfl
example : checks false "var f=Object.getOwnPropertyDescriptor(function(){'use\\x20strict';return arguments;}(),'callee').get;assert.sameValue(f,f);" = (false,false) := by kernel_rfl
example : checks false "var f=Object.getOwnPropertyDescriptor(function(){return arguments;}(),'callee').get;assert.sameValue(f,f);" = (false,false) := by kernel_rfl

end Tests
end JsProof.Test262.ThrowType
