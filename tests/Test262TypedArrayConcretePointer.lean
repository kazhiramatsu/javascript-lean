import Test262TypedArrayConcrete
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedArrayConcrete.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem pointer_ok : checked r#"assert.sameValue(Uint8Array.prototype,Object.getPrototypeOf(new Uint8Array(0)));verifyProperty(Uint8Array,'prototype',{enumerable:false,configurable:false,writable:false});"# = some true := by kernel_rfl

theorem pointer_replaced : checked r#"assert.sameValue(Uint8Array.prototype,Object.getPrototypeOf(new Int8Array(0)));verifyProperty(Uint8Array,'prototype',{enumerable:false,configurable:false,writable:false});"# = some false := by kernel_rfl

theorem pointer_unfrozen : checked r#"assert.sameValue(Uint32Array.prototype,Object.getPrototypeOf(new Uint32Array(0)));verifyProperty(Uint32Array,'prototype',{enumerable:false,configurable:false,writable:true});"# = some false := by kernel_rfl

theorem pointer_deleted : checked r#"assert.sameValue(Int16Array.prototype,Object.getPrototypeOf(new Int16Array(0)));verifyProperty(Int16Array,'prototype',{enumerable:false,configurable:true,writable:false});"# = some false := by kernel_rfl

theorem pointer_expected : checked r#"verifyProperty(BigInt64Array,'prototype',{enumerable:false,configurable:false,writable:false,value:BigInt64Array.prototype});"# = some true := by kernel_rfl

theorem pointer_other : checked r#"verifyProperty(BigInt64Array,'prototype',{enumerable:false,configurable:false,writable:false,value:BigUint64Array.prototype});"# = some false := by kernel_rfl

theorem pointer_back : checked r#"assert.sameValue(Float32Array.prototype.constructor,Float32Array);verifyNotEnumerable(Float32Array.prototype,'constructor');verifyWritable(Float32Array.prototype,'constructor');verifyConfigurable(Float32Array.prototype,'constructor');"# = some true := by kernel_rfl

theorem pointer_swapped : checked r#"assert.sameValue(Float32Array.prototype.constructor,Float64Array);verifyNotEnumerable(Float32Array.prototype,'constructor');verifyWritable(Float32Array.prototype,'constructor');verifyConfigurable(Float32Array.prototype,'constructor');"# = some false := by kernel_rfl

theorem pointer_readonly : checked r#"assert.sameValue(Uint16Array.prototype.constructor,Uint16Array);verifyNotEnumerable(Uint16Array.prototype,'constructor');verifyNotWritable(Uint16Array.prototype,'constructor');verifyConfigurable(Uint16Array.prototype,'constructor');"# = some false := by kernel_rfl

theorem pointer_reverse : checked r#"verifyProperty(Int32Array.prototype,'constructor',{enumerable:false,configurable:true,writable:true,value:Int32Array});"# = some true := by kernel_rfl

theorem pointer_arity : checked r#"verifyProperty(Uint32Array,'length',{enumerable:false,configurable:true,writable:false,value:3});"# = some true := by kernel_rfl

theorem pointer_name : checked r#"verifyProperty(Uint32Array,'name',{enumerable:false,configurable:true,writable:false,value:'Uint32Array'});"# = some true := by kernel_rfl

end JsProof.Test262.TypedArrayConcrete.Controls

#print axioms JsProof.Test262.TypedArrayConcrete.Controls.pointer_ok
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.pointer_replaced
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.pointer_unfrozen
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.pointer_deleted
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.pointer_expected
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.pointer_other
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.pointer_back
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.pointer_swapped
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.pointer_readonly
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.pointer_reverse
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.pointer_arity
#print axioms JsProof.Test262.TypedArrayConcrete.Controls.pointer_name
