import Test262ArraySize
import Test262Reflexivity

/-!
Computed keys, descriptor order, missing-value definitions and host
realm boundaries with synthetic inputs.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option exponentiation.threshold 4096
set_option maxHeartbeats 2400000

#print axioms JsProof.Objects.Arrays.SetLength.apply
#print axioms JsProof.Objects.Arrays.SetLength.invoke
#print axioms JsProof.Objects.Arrays.SetLength.commit_iff
#print axioms JsProof.Objects.Arrays.SetLength.applied_iff
#print axioms JsProof.Objects.Arrays.SetLength.Applied.unique
#print axioms JsProof.Objects.Arrays.SetLength.current_realm
#print axioms JsProof.Objects.Arrays.SetLength.restore
#print axioms JsProof.Objects.Arrays.SetLength.no_value
#print axioms JsProof.Objects.Arrays.SetLength.first_abrupt
#print axioms JsProof.Objects.Arrays.SetLength.second_abrupt
#print axioms JsProof.Objects.Arrays.SetLength.before_validation
#print axioms JsProof.Objects.Arrays.SetLength.normal_iff
#print axioms JsProof.Objects.Arrays.SetLength.locked_by_conversion
#print axioms JsProof.Objects.Arrays.SetLength.no_unlock
#print axioms JsProof.Objects.Arrays.SetLength.reenable_rejected
#print axioms JsProof.Objects.Arrays.SetLength.same_small
#print axioms JsProof.Objects.Arrays.SetLength.zero
#print axioms JsProof.Objects.Arrays.SetLength.set_iff
#print axioms JsProof.Objects.Arrays.SetLength.evaluated_iff
#print axioms JsProof.Objects.Arrays.SetLength.invoked_iff
#print axioms JsProof.Objects.Arrays.SetLength.report_abrupt
#print axioms JsProof.Objects.Arrays.SetLength.locked_first
#print axioms JsProof.Test262.ArraySize.lexAll
#print axioms JsProof.Test262.ArraySize.parse
#print axioms JsProof.Test262.ArraySize.verify
#print axioms JsProof.Test262.ArraySize.Read.concatenated
#print axioms JsProof.Test262.ArraySize.applied_lock
#print axioms JsProof.Test262.ArraySize.attributes
#print axioms JsProof.Test262.ArraySize.definition
#print axioms JsProof.Test262.ArraySize.Foreign.located
#print axioms JsProof.Test262.ArraySize.Foreign.current_error
#print axioms JsProof.Test262.ArraySize.Foreign.failed
#print axioms JsProof.Test262.ArraySize.Attempt.check_iff
#print axioms JsProof.Test262.ArraySize.Attempt.effect
#print axioms JsProof.Test262.ArraySize.verify_iff
#print axioms JsProof.Test262.ArraySize.passBoth

def sample (source : String) (helper : Bool) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any (verify helper)
  | _ => false

theorem computed : sample "assert.throws(RangeError,function(){Object.defineProperty([],'le'+'ngth',{value:-4,configurable:true});});" false = true := by
  kernel_rfl
#print axioms JsProof.Test262.ArraySize.computed

theorem incompatible : sample "assert(!Reflect.defineProperty([],'length',{set:function(_value){}}));" false = true := by
  kernel_rfl
#print axioms JsProof.Test262.ArraySize.incompatible

theorem getter_unused : sample "assert.throws(TypeError,function(){Object.defineProperty([],'length',{get:function(){throw new Test262Error('x');},});});" false = true := by
  kernel_rfl
#print axioms JsProof.Test262.ArraySize.getter_unused

theorem locked : sample "var array=[];Object.defineProperty(array,'length',{writable:false});assert.throws(TypeError,function(){Object.defineProperty(array,'length',{writable:true});});" false = true := by
  kernel_rfl
#print axioms JsProof.Test262.ArraySize.locked

theorem realm_rejection : sample "var OArray=$262.createRealm().global.Array;var array=new OArray();assert.throws(RangeError,function(){array.length=4294967297;});" true = true := by
  kernel_rfl
#print axioms JsProof.Test262.ArraySize.realm_rejection

theorem type_mismatch : sample "assert.throws(TypeError,function(){Object.defineProperty([],'le'+'ngth',{value:-4,configurable:true});});" false = false := by
  kernel_rfl
#print axioms JsProof.Test262.ArraySize.type_mismatch

theorem zero_valid : sample "assert.throws(RangeError,function(){Object.defineProperty([],'le'+'ngth',{value:-0,configurable:false});});" false = false := by
  kernel_rfl
#print axioms JsProof.Test262.ArraySize.zero_valid

theorem wrong_name : sample "assert.throws(RangeError,function(){Object.defineProperty([],'le'+'nth',{value:-4,configurable:true});});" false = false := by
  kernel_rfl
#print axioms JsProof.Test262.ArraySize.wrong_name

theorem not_overflow : sample "var OArray=$262.createRealm().global.Array;var array=new OArray();assert.throws(RangeError,function(){array.length=4294967295;});" true = false := by
  kernel_rfl
#print axioms JsProof.Test262.ArraySize.not_overflow

theorem missing_host : sample "var OArray=$262.createRealm().global.Array;var array=new OArray();assert.throws(RangeError,function(){array.length=4294967297;});" false = false := by
  kernel_rfl
#print axioms JsProof.Test262.ArraySize.missing_host
end JsProof.Test262.ArraySize
