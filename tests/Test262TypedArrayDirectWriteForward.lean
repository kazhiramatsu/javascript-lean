import Test262TypedArrayDirectWrite
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedArrayDirectWrite.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem forward_fresh : checked r#"let sink={};let src=new Int32Array(2);let times=0;const arg={valueOf(){times++;return 9;}};assert(Reflect.set(src,1,arg,sink));assert.sameValue(times,0);assert.sameValue(sink[1],arg);"# = some true := by kernel_rfl

theorem forward_no_call : checked r#"let sink={};let src=new Int32Array(2);let times=0;const arg={valueOf(){times++;return 9;}};assert(Reflect.set(src,1,arg,sink));assert.sameValue(times,1);assert.sameValue(sink[1],arg);"# = some false := by kernel_rfl

theorem forward_fresh_key : checked r#"let sink={};let src=new Int32Array(2);let times=0;const arg={valueOf(){times++;return 9;}};assert(Reflect.set(src,1,arg,sink));assert.sameValue(times,0);assert.sameValue(sink[0],arg);"# = some false := by kernel_rfl

theorem forward_outside : checked r#"let sink={};let src=new Int32Array(2);let times=0;const arg={valueOf(){times++;return 9;}};assert(Reflect.set(src,2,arg,sink));assert.sameValue(times,0);"# = some true := by kernel_rfl

theorem forward_invalid_write : checked r#"let sink={};let src=new Int32Array(2);let times=0;const arg={valueOf(){times++;return 9;}};assert(Reflect.set(src,2,arg,sink));assert.sameValue(times,0);assert.sameValue(sink[2],arg);"# = some false := by kernel_rfl

theorem forward_primitive : checked r#"let sink="s";let src=new Int32Array(2);let times=0;const arg={valueOf(){times++;return 9;}};assert(Reflect.set(src,0,arg,sink));assert.sameValue(times,0);"# = some false := by kernel_rfl

theorem forward_primitive_miss : checked r#"let sink="s";let src=new Int32Array(2);let times=0;const arg={valueOf(){times++;return 9;}};assert(Reflect.set(src,2,arg,sink));assert.sameValue(times,0);"# = some true := by kernel_rfl

theorem forward_parent : checked r#"let sink=new Int32Array(2);let src=Object.create(sink);let times=0;const arg={valueOf(){times++;return 9;}};assert(Reflect.set(src,2,arg,sink));assert.sameValue(times,1);"# = some true := by kernel_rfl

theorem forward_coercion : checked r#"let sink=new Int32Array(2);let src=Object.create(sink);let times=0;const arg={valueOf(){times++;return 9;}};assert(Reflect.set(src,2,arg,sink));assert.sameValue(times,0);"# = some false := by kernel_rfl

theorem forward_negzero : checked r#"let sink=new Int32Array(2);let src=Object.create(sink);let times=0;const arg={valueOf(){times++;return 9;}};assert(Reflect.set(src,"-0",arg,sink));assert.sameValue(times,1);"# = some true := by kernel_rfl

theorem forward_zero : checked r#"let sink={};let src=new Int32Array(2);let times=0;const arg={valueOf(){times++;return 9;}};assert(Reflect.set(src,-0,arg,sink));assert.sameValue(times,0);assert.sameValue(sink[0],arg);"# = some true := by kernel_rfl

theorem forward_text : checked r#"let sink={};let src=new Int32Array(2);let times=0;const arg={valueOf(){times++;return 9;}};assert(Reflect.set(src,"-0",arg,sink));assert.sameValue(times,0);assert.sameValue(sink[0],arg);"# = some false := by kernel_rfl

end JsProof.Test262.TypedArrayDirectWrite.Controls

#print axioms JsProof.Test262.TypedArrayDirectWrite.Controls.forward_fresh
#print axioms JsProof.Test262.TypedArrayDirectWrite.Controls.forward_no_call
#print axioms JsProof.Test262.TypedArrayDirectWrite.Controls.forward_fresh_key
#print axioms JsProof.Test262.TypedArrayDirectWrite.Controls.forward_outside
#print axioms JsProof.Test262.TypedArrayDirectWrite.Controls.forward_invalid_write
#print axioms JsProof.Test262.TypedArrayDirectWrite.Controls.forward_primitive
#print axioms JsProof.Test262.TypedArrayDirectWrite.Controls.forward_primitive_miss
#print axioms JsProof.Test262.TypedArrayDirectWrite.Controls.forward_parent
#print axioms JsProof.Test262.TypedArrayDirectWrite.Controls.forward_coercion
#print axioms JsProof.Test262.TypedArrayDirectWrite.Controls.forward_negzero
#print axioms JsProof.Test262.TypedArrayDirectWrite.Controls.forward_zero
#print axioms JsProof.Test262.TypedArrayDirectWrite.Controls.forward_text
