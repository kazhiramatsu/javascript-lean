import Test262TypedArrayDirectWrite
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TypedArrayDirectWrite.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem counter_const : accepted "let sink={};let src=new Int32Array(2);const times=0;const arg={valueOf(){times++;return 9;}};assert(Reflect.set(src,1,arg,sink));assert.sameValue(times,0);assert.sameValue(sink[1],arg);" = false := by kernel_rfl

theorem postfix_line : accepted "let sink={};let src=new Int32Array(2);let times=0;const arg={valueOf(){times\n++;return 9;}};assert(Reflect.set(src,1,arg,sink));assert.sameValue(times,0);assert.sameValue(sink[1],arg);" = false := by kernel_rfl

theorem postfix_comment : accepted "let sink={};let src=new Int32Array(2);let times=0;const arg={valueOf(){times/*\r\n*/++;return 9;}};assert(Reflect.set(src,1,arg,sink));assert.sameValue(times,0);assert.sameValue(sink[1],arg);" = false := by kernel_rfl

theorem split_increment : accepted "let sink={};let src=new Int32Array(2);let times=0;const arg={valueOf(){times+ +;return 9;}};assert(Reflect.set(src,1,arg,sink));assert.sameValue(times,0);assert.sameValue(sink[1],arg);" = false := by kernel_rfl

theorem alias : accepted "let sink={};let sink=new Int32Array(2);let times=0;const arg={valueOf(){times++;return 9;}};assert(Reflect.set(sink,1,arg,sink));assert.sameValue(times,0);assert.sameValue(sink[1],arg);" = false := by kernel_rfl

theorem shadow : accepted "let sink={};let src=new Int32Array(2);let times=0;const Reflect={valueOf(){times++;return 9;}};assert(Reflect.set(src,1,Reflect,sink));assert.sameValue(times,0);assert.sameValue(sink[1],Reflect);" = false := by kernel_rfl

theorem method : accepted "let sink={};let src=new Int32Array(2);let times=0;const arg={toString(){times++;return 9;}};assert(Reflect.set(src,1,arg,sink));assert.sameValue(times,0);assert.sameValue(sink[1],arg);" = false := by kernel_rfl

theorem alternate : accepted "let sink={};let src=new Int32Array(2);let times=0;const arg={valueOf(){times++;return 9;}};assert(Reflect.set(src,1,arg,src));assert.sameValue(times,0);assert.sameValue(sink[1],arg);" = false := by kernel_rfl

theorem different_read : accepted "let sink={};let src=new Int32Array(2);let times=0;const arg={valueOf(){times++;return 9;}};assert(Reflect.set(src,1,arg,sink));assert.sameValue(times,0);assert.sameValue(src[1],arg);" = false := by kernel_rfl

theorem capture : accepted "let block=new ArrayBuffer(0,{maxByteLength:1});const a=new Int8Array(block);const i=0;let rhs={valueOf(){a.resize(1);return 32;}};assert.sameValue(a.length,0);a[i]=rhs;assert.sameValue(a.length,1);assert.sameValue(a[0],32);" = false := by kernel_rfl

theorem unbound_index : accepted "let block=new ArrayBuffer(0,{maxByteLength:1});const a=new Int8Array(block);const i=0;let rhs={valueOf(){block.resize(1);return 32;}};assert.sameValue(a.length,0);a[j]=rhs;assert.sameValue(a.length,1);assert.sameValue(a[0],32);" = false := by kernel_rfl

theorem signed_line : accepted "let block=new ArrayBuffer(0,{maxByteLength:1});const a=new Int8Array(block);const i=0;let rhs={valueOf(){block.resize(1);return\r32;}};assert.sameValue(a.length,0);a[i]=rhs;assert.sameValue(a.length,1);assert.sameValue(a[0],32);" = false := by kernel_rfl

theorem copy : accepted "let block=new ArrayBuffer(0,{maxByteLength:1});const a=new Int8Array(1);const i=0;let rhs={valueOf(){block.resize(1);return 32;}};assert.sameValue(a.length,0);a[i]=rhs;assert.sameValue(a.length,1);assert.sameValue(a[0],32);" = false := by kernel_rfl

theorem extra_index : accepted "let block=new ArrayBuffer(0,{maxByteLength:1});const a=new Int8Array(block);const i=0;let rhs={valueOf(){block.resize(1);return 32;}};assert.sameValue(a.length,0);a[i]=rhs;a[i]=rhs;assert.sameValue(a.length,1);assert.sameValue(a[0],32);" = false := by kernel_rfl

theorem extra : accepted "const data=[-1n,18446744073709551621n,9223372036854775808n];const dst=new BigInt64Array(1);dst[0]=data[1];assert.sameValue(dst[0],5n);dst[0]=4n;" = false := by kernel_rfl

theorem other_target : accepted "const data=[-1n,18446744073709551621n,9223372036854775808n];const dst=new BigInt64Array(1);data[0]=data[1];assert.sameValue(dst[0],5n);" = false := by kernel_rfl

theorem missing_n : accepted "const data=[-1,18446744073709551621n,9223372036854775808n];const dst=new BigInt64Array(1);dst[0]=data[1];assert.sameValue(dst[0],5n);" = false := by kernel_rfl

theorem space_n : accepted "const data=[-1 n,18446744073709551621n,9223372036854775808n];const dst=new BigInt64Array(1);dst[0]=data[1];assert.sameValue(dst[0],5n);" = false := by kernel_rfl

theorem index : accepted "const data=[-1n,18446744073709551621n,9223372036854775808n];const dst=new BigInt64Array(1);dst[0]=data[1];assert.sameValue(dst[1],5n);" = false := by kernel_rfl

theorem missing_row : accepted "const data=[-1n,18446744073709551621n,9223372036854775808n];const dst=new BigInt64Array(1);" = false := by kernel_rfl

end JsProof.Test262.TypedArrayDirectWrite.Boundary

#print axioms JsProof.Test262.TypedArrayDirectWrite.Boundary.counter_const
#print axioms JsProof.Test262.TypedArrayDirectWrite.Boundary.postfix_line
#print axioms JsProof.Test262.TypedArrayDirectWrite.Boundary.postfix_comment
#print axioms JsProof.Test262.TypedArrayDirectWrite.Boundary.split_increment
#print axioms JsProof.Test262.TypedArrayDirectWrite.Boundary.alias
#print axioms JsProof.Test262.TypedArrayDirectWrite.Boundary.shadow
#print axioms JsProof.Test262.TypedArrayDirectWrite.Boundary.method
#print axioms JsProof.Test262.TypedArrayDirectWrite.Boundary.alternate
#print axioms JsProof.Test262.TypedArrayDirectWrite.Boundary.different_read
#print axioms JsProof.Test262.TypedArrayDirectWrite.Boundary.capture
#print axioms JsProof.Test262.TypedArrayDirectWrite.Boundary.unbound_index
#print axioms JsProof.Test262.TypedArrayDirectWrite.Boundary.signed_line
#print axioms JsProof.Test262.TypedArrayDirectWrite.Boundary.copy
#print axioms JsProof.Test262.TypedArrayDirectWrite.Boundary.extra_index
#print axioms JsProof.Test262.TypedArrayDirectWrite.Boundary.extra
#print axioms JsProof.Test262.TypedArrayDirectWrite.Boundary.other_target
#print axioms JsProof.Test262.TypedArrayDirectWrite.Boundary.missing_n
#print axioms JsProof.Test262.TypedArrayDirectWrite.Boundary.space_n
#print axioms JsProof.Test262.TypedArrayDirectWrite.Boundary.index
#print axioms JsProof.Test262.TypedArrayDirectWrite.Boundary.missing_row
