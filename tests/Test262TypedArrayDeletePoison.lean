import Test262TypedArrayDelete
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedArrayDelete.Controls

private def checked (source : String) : Option (Bool × Bool) :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check false ss,check true ss)
    | none => none
  | .error _ => none

theorem poison_minus : checked r#"testWithTypedArrayConstructors(function(C, make) { let p=TypedArray.prototype;  Object.defineProperty(p,"-0",{configurable:true,get(){throw new Test262Error("read");}}); let a = new C(make(1)); assert.sameValue(delete a["-0"],true);assert.throws(TypeError,()=>{delete a[-0];}); });"# = some (false,true) := by kernel_rfl

theorem poison_sloppy : checked r#"testWithTypedArrayConstructors(function(C, make) { let p=TypedArray.prototype;  Object.defineProperty(p,"-0",{configurable:true,get(){throw new Test262Error("read");}}); let a = new C(make(1)); assert.sameValue(delete a["-0"],true);assert.sameValue(delete a[-0],false); });"# = some (true,false) := by kernel_rfl

theorem poison_pair : checked r#"testWithBigIntTypedArrayConstructors(function(C, make) { let p=TypedArray.prototype;  let d={configurable:true,get(){throw new Test262Error("read");}}; Object.defineProperties(p,{["-1"]:d,["1"]:d,}); let a = new C(make(1)); assert.sameValue(delete a[-1],true);assert.sameValue(delete a[1],true); });"# = some (true,true) := by kernel_rfl

theorem poison_pair_bad : checked r#"testWithBigIntTypedArrayConstructors(function(C, make) { let p=TypedArray.prototype;  let d={configurable:true,get(){throw new Test262Error("read");}}; Object.defineProperties(p,{["-1"]:d,["1"]:d,}); let a = new C(make(1)); assert.sameValue(delete a[-1],true);assert.throws(TypeError,()=>{delete a[1];}); });"# = some (false,false) := by kernel_rfl

theorem poison_shared : checked r#"testWithBigIntTypedArrayConstructors(function(C) { let p=TypedArray.prototype;  let d={configurable:true,get(){throw new Test262Error("read");}}; Object.defineProperties(p,{["-1"]:d,["1"]:d,}); var b=new SharedArrayBuffer(C.BYTES_PER_ELEMENT * 1); let a=new C(b); assert.throws(TypeError,()=>{delete a[0];}); }, null, ["passthrough"]);"# = some (false,true) := by kernel_rfl

theorem poison_shared_sloppy : checked r#"testWithTypedArrayConstructors(function(C) { let p=TypedArray.prototype;  let d={configurable:true,get(){throw new Test262Error("read");}}; Object.defineProperties(p,{["-1"]:d,["1"]:d,}); var b=new SharedArrayBuffer(C.BYTES_PER_ELEMENT * 1); let a=new C(b); assert.sameValue(delete a[0],false); }, null, ["passthrough"]);"# = some (true,false) := by kernel_rfl

theorem poison_shared_miss : checked r#"testWithTypedArrayConstructors(function(C) { let p=TypedArray.prototype;  let d={configurable:true,get(){throw new Test262Error("read");}}; Object.defineProperties(p,{["-1"]:d,["1"]:d,}); var b=new SharedArrayBuffer(C.BYTES_PER_ELEMENT * 1); let a=new C(b); assert.sameValue(delete a[1],true); }, null, ["passthrough"]);"# = some (true,true) := by kernel_rfl

end JsProof.Test262.TypedArrayDelete.Controls

#print axioms JsProof.Test262.TypedArrayDelete.Controls.poison_minus
#print axioms JsProof.Test262.TypedArrayDelete.Controls.poison_sloppy
#print axioms JsProof.Test262.TypedArrayDelete.Controls.poison_pair
#print axioms JsProof.Test262.TypedArrayDelete.Controls.poison_pair_bad
#print axioms JsProof.Test262.TypedArrayDelete.Controls.poison_shared
#print axioms JsProof.Test262.TypedArrayDelete.Controls.poison_shared_sloppy
#print axioms JsProof.Test262.TypedArrayDelete.Controls.poison_shared_miss
