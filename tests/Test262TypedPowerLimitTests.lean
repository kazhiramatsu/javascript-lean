import Test262TypedPowerLimit

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedPowerLimit.Checks
open Objects Values
open TypedArrays.Reserve (gate)
open ArraySearch (limit)

-- The same length can force the standard error, trigger a resource
-- error, or leave the byte gate normally.
example : gate .uint16 limit true = .excessive := rfl
example : gate .bigInt64 limit false = .excessive := rfl
example : gate .uint8 limit true = .proceed limit := rfl
example : gate .uint8 limit false = .unavailable := rfl
example : gate .clamped (limit+1) true = .excessive := rfl
example : gate .float64 (limit/8) true = .proceed ((limit/8)*8) := rfl

def accepts (s : String) : Bool :=
  match lexAll s with
  | .ok ts => match parse ts with
    | some p => verify p
    | none => false
  | _ => false

def sample (idx : String) :=
  "testWithTypedArrayConstructors((TA,makeCtorArg)=>{var arr=new TA(makeCtorArg([2,4]));" ++
  "assert.throws(RangeError,function(){arr.with(" ++ idx ++ ",9);});});"

example : accepts (sample "2**53+1") = true := by kernel_rfl
example : accepts (sample "-(2 ** 53)-4") = true := by kernel_rfl
example : accepts (sample "2 * * 53 + 1") = false := by kernel_rfl
example : accepts (sample "-2**53-1") = false := by kernel_rfl
example : accepts (sample "2**53++1") = false := by kernel_rfl
example : accepts (sample "2**52+1") = false := by kernel_rfl
example : ready [.number (.ofNat 3),.number (.ofNat 5)]
    [⟨.literal (.ofNat 1),.ofNat 8⟩,⟨.power false 2,.ofNat 9⟩] = false := by kernel_rfl
example : ready [.number (.ofNat 3),.number (.ofNat 5)]
    [⟨.literal .negInfinity,.ofNat 8⟩,⟨.power true 2,.ofNat 9⟩] = true := by kernel_rfl
example : accepts "var obj={length:Math.pow(2,53)};testWithBigIntTypedArrayConstructors(function(TA){assert.throws(RangeError,function(){new TA(obj);});},null,['passthrough']);" = true :=
  by kernel_rfl
example : accepts "var obj={length:Math.pow(2,53)};testWithTypedArrayConstructors(function(TA){assert.throws(TypeError,function(){new TA(obj);});},null,['passthrough']);" = false :=
  by kernel_rfl

#print axioms JsProof.Test262.TypedPowerLimit.passBoth
#print axioms JsProof.Test262.TypedPowerLimit.ArrayLike.all_iff
#print axioms JsProof.Test262.TypedPowerLimit.ArrayLike.resource_control
#print axioms JsProof.Test262.TypedPowerLimit.positive
#print axioms JsProof.Test262.TypedPowerLimit.negative
#print axioms JsProof.Test262.TypedPowerLimit.tie
#print axioms JsProof.Objects.TypedArrays.Reserve.gate_iff
#print axioms JsProof.Objects.TypedArrays.Reserve.one_byte
#print axioms JsProof.Objects.TypedArrays.Reserve.attached
end JsProof.Test262.TypedPowerLimit.Checks
