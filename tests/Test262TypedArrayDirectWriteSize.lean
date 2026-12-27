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

theorem size_fits : checked r#"let block=new ArrayBuffer(1,{maxByteLength:3});const a=new Int8Array(block);const i=2;let rhs={valueOf(){block.resize(3);return 44;}};assert.sameValue(a.length,1);a[i]=rhs;assert.sameValue(a.length,3);assert.sameValue(a[2],44);"# = some true := by kernel_rfl

theorem size_stale : checked r#"let block=new ArrayBuffer(1,{maxByteLength:3});const a=new Int8Array(block);const i=2;let rhs={valueOf(){block.resize(3);return 44;}};assert.sameValue(a.length,1);a[i]=rhs;assert.sameValue(a.length,3);assert.sameValue(a[2],undefined);"# = some false := by kernel_rfl

theorem size_wrong_length : checked r#"let block=new ArrayBuffer(1,{maxByteLength:3});const a=new Int8Array(block);const i=2;let rhs={valueOf(){block.resize(3);return 44;}};assert.sameValue(a.length,1);a[i]=rhs;assert.sameValue(a.length,1);assert.sameValue(a[2],44);"# = some false := by kernel_rfl

theorem size_shrink : checked r#"let block=new ArrayBuffer(2,{maxByteLength:3});const a=new Int8Array(block);const i=1;let rhs={valueOf(){block.resize(1);return 23;}};assert.sameValue(a.length,2);a[i]=rhs;assert.sameValue(a.length,1);assert.sameValue(a[1],undefined);"# = some true := by kernel_rfl

theorem size_shrunken : checked r#"let block=new ArrayBuffer(2,{maxByteLength:3});const a=new Int8Array(block);const i=1;let rhs={valueOf(){block.resize(1);return 23;}};assert.sameValue(a.length,2);a[i]=rhs;assert.sameValue(a.length,1);assert.sameValue(a[1],23);"# = some false := by kernel_rfl

theorem size_overflow : checked r#"let block=new ArrayBuffer(0,{maxByteLength:1});const a=new Int8Array(block);const i=0;let rhs={valueOf(){block.resize(1);return 300;}};assert.sameValue(a.length,0);a[i]=rhs;assert.sameValue(a.length,1);assert.sameValue(a[0],44);"# = some true := by kernel_rfl

theorem size_no_modulo : checked r#"let block=new ArrayBuffer(0,{maxByteLength:1});const a=new Int8Array(block);const i=0;let rhs={valueOf(){block.resize(1);return 300;}};assert.sameValue(a.length,0);a[i]=rhs;assert.sameValue(a.length,1);assert.sameValue(a[0],300);"# = some false := by kernel_rfl

theorem size_neighbor : checked r#"let block=new ArrayBuffer(1,{maxByteLength:2});const a=new Int8Array(block);const i=0;let rhs={valueOf(){block.resize(2);return 10;}};assert.sameValue(a.length,1);a[i]=rhs;assert.sameValue(a.length,2);assert.sameValue(a[1],0);"# = some true := by kernel_rfl

theorem size_minus : checked r#"let block=new ArrayBuffer(0,{maxByteLength:1});const a=new Int8Array(block);const i="-0";let rhs={valueOf(){block.resize(1);return 91;}};assert.sameValue(a.length,0);a[i]=rhs;assert.sameValue(a.length,1);assert.sameValue(a[0],0);"# = some true := by kernel_rfl

theorem size_negative : checked r#"let block=new ArrayBuffer(0,{maxByteLength:1});const a=new Int8Array(block);const i=-0;let rhs={valueOf(){block.resize(1);return 91;}};assert.sameValue(a.length,0);a[i]=rhs;assert.sameValue(a.length,1);assert.sameValue(a[0],91);"# = some true := by kernel_rfl

end JsProof.Test262.TypedArrayDirectWrite.Controls

#print axioms JsProof.Test262.TypedArrayDirectWrite.Controls.size_fits
#print axioms JsProof.Test262.TypedArrayDirectWrite.Controls.size_stale
#print axioms JsProof.Test262.TypedArrayDirectWrite.Controls.size_wrong_length
#print axioms JsProof.Test262.TypedArrayDirectWrite.Controls.size_shrink
#print axioms JsProof.Test262.TypedArrayDirectWrite.Controls.size_shrunken
#print axioms JsProof.Test262.TypedArrayDirectWrite.Controls.size_overflow
#print axioms JsProof.Test262.TypedArrayDirectWrite.Controls.size_no_modulo
#print axioms JsProof.Test262.TypedArrayDirectWrite.Controls.size_neighbor
#print axioms JsProof.Test262.TypedArrayDirectWrite.Controls.size_minus
#print axioms JsProof.Test262.TypedArrayDirectWrite.Controls.size_negative
