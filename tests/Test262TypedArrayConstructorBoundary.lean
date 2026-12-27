import Test262TypedArrayConstructor
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TypedArrayConstructors.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem missing_probe : accepted "assert.throws(TypeError,()=>{let v=new Uint8Array(1);new v.map(()=>{});});" = false := by kernel_rfl

theorem missing_attempt : accepted "assert.sameValue(isConstructor(TypedArray.prototype.map),false);" = false := by kernel_rfl

theorem wrong_type : accepted "assert.sameValue(isConstructor(TypedArray.prototype.map),false);assert.throws(RangeError,()=>{let v=new Uint8Array(1);new v.map(()=>{});});" = false := by kernel_rfl

theorem wrong_helper : accepted "assert.sameValue(isCallable(TypedArray.prototype.map),false);assert.throws(TypeError,()=>{let v=new Uint8Array(1);new v.map(()=>{});});" = false := by kernel_rfl

theorem reassignment : accepted "assert.sameValue(isConstructor(TypedArray.prototype.map),false);assert.throws(TypeError,()=>{let v=new Uint8Array(1);v={};new v.map(()=>{});});" = false := by kernel_rfl

theorem argument_effect : accepted "assert.sameValue(isConstructor(TypedArray.prototype.map),false);assert.throws(TypeError,()=>{let v=new Uint8Array(1);new v.map(sideEffect());});" = false := by kernel_rfl

theorem callback_effect : accepted "assert.sameValue(isConstructor(TypedArray.prototype.map),false);assert.throws(TypeError,()=>{let v=new Uint8Array(1);new v.map(()=>{f();});});" = false := by kernel_rfl

theorem line_break : accepted "assert.sameValue(isConstructor(TypedArray.prototype.map),false);assert.throws(TypeError,()\\n=>{let v=new Uint8Array(1);new v.map(()=>{});});" = false := by kernel_rfl

theorem cr_break : accepted "assert.sameValue(isConstructor(TypedArray.prototype.map),false);assert.throws(TypeError,()\\r=>{let v=new Uint8Array(1);new v.map(()=>{});});" = false := by kernel_rfl

theorem crlf_break : accepted "assert.sameValue(isConstructor(TypedArray.prototype.map),false);assert.throws(TypeError,()\\r\\n=>{let v=new Uint8Array(1);new v.map(()=>{});});" = false := by kernel_rfl

theorem arg_line : accepted "assert.sameValue(isConstructor(TypedArray.prototype.map),false);assert.throws(TypeError,()=>{let v=new Uint8Array(1);new v.map(()\\n=>{});});" = false := by kernel_rfl

theorem separated_arrow : accepted "assert.sameValue(isConstructor(TypedArray.prototype.map),false);assert.throws(TypeError,()= >{let v=new Uint8Array(1);new v.map(()=>{});});" = false := by kernel_rfl

theorem question_mark : accepted "assert.sameValue(isConstructor(TypedArray.prototype.map),false);assert.throws(TypeError,()?{let v=new Uint8Array(1);new v.map(()=>{});});" = false := by kernel_rfl

theorem wrong_computed : accepted "assert.sameValue(isConstructor(TypedArray.prototype.map),false);assert.throws(TypeError,()=>{let v=new Uint8Array(1);new v['map'](()=>{});});" = false := by kernel_rfl

theorem wrong_symbol : accepted "assert.sameValue(isConstructor(TypedArray.prototype.map),false);assert.throws(TypeError,()=>{let v=new Uint8Array(1);new v[Symbol.species](()=>{});});" = false := by kernel_rfl

theorem double_new : accepted "assert.sameValue(isConstructor(TypedArray.prototype.map),false);assert.throws(TypeError,()=>{let v=new Uint8Array(1);new new v.map(()=>{});});" = false := by kernel_rfl

theorem unknown_array : accepted "assert.sameValue(isConstructor(TypedArray.prototype.map),false);assert.throws(TypeError,()=>{let v=new Int128Array(1);new v.map(()=>{});});" = false := by kernel_rfl

theorem fake_ctor : accepted "assert.sameValue(isConstructor(TypedArray.prototype.map),false);assert.throws(TypeError,()=>{let v=new TypedArray(1);new v.map(()=>{});});" = false := by kernel_rfl

theorem too_large : accepted "assert.sameValue(isConstructor(TypedArray.prototype.map),false);assert.throws(TypeError,()=>{let v=new Uint8Array(4097);new v.map(()=>{});});" = false := by kernel_rfl

theorem negative : accepted "assert.sameValue(isConstructor(TypedArray.prototype.map),false);assert.throws(TypeError,()=>{let v=new Uint8Array(-1);new v.map(()=>{});});" = false := by kernel_rfl

theorem prefix_effect : accepted "var a=0;assert.sameValue(isConstructor(TypedArray.prototype.map),false);assert.throws(TypeError,()=>{let v=new Uint8Array(1);new v.map(()=>{});});" = false := by kernel_rfl

theorem trailing : accepted "assert.sameValue(isConstructor(TypedArray.prototype.map),false);assert.throws(TypeError,()=>{let v=new Uint8Array(1);new v.map(()=>{});});void 0;" = false := by kernel_rfl

theorem extra : accepted "assert.sameValue(isConstructor(TypedArray.prototype.map),false,0);assert.throws(TypeError,()=>{let v=new Uint8Array(1);new v.map(()=>{});});" = false := by kernel_rfl

theorem leading_zero : accepted "assert.sameValue(isConstructor(TypedArray.prototype.map),false);assert.throws(TypeError,()=>{let v=new Uint8Array(01);new v.map(()=>{});});" = false := by kernel_rfl

theorem long_args : accepted "assert.sameValue(isConstructor(TypedArray.prototype.map),false);assert.throws(TypeError,()=>{let v=new Uint8Array(1);new v.map(1,2,3,4,5,6,7,8,9);});" = false := by kernel_rfl

theorem invalid_rhs : accepted "assert.sameValue(isConstructor(TypedArray.prototype.map),0);assert.throws(TypeError,()=>{let v=new Uint8Array(1);new v.map(()=>{});});" = false := by kernel_rfl

theorem arrow_wrong : accepted "assert.sameValue(isConstructor(TypedArray.prototype.map),false);assert.throws(TypeError,()=>{let v=new Uint8Array(1);new v.map(function(){return 0;});});" = false := by kernel_rfl

theorem dynamic_symbol : accepted "assert.sameValue(isConstructor(TypedArray.prototype.map),false);assert.throws(TypeError,()=>{let v=new Uint8Array(1);new v[x](()=>{});});" = false := by kernel_rfl

theorem name_TypedArray : accepted "assert.sameValue(isConstructor(TypedArray.prototype.map),false);assert.throws(TypeError,()=>{let TypedArray=new Uint8Array(1);new TypedArray.map();});" = false := by kernel_rfl

theorem name_Symbol : accepted "assert.sameValue(isConstructor(TypedArray.prototype.map),false);assert.throws(TypeError,()=>{let Symbol=new Uint8Array(1);new Symbol.map();});" = false := by kernel_rfl

theorem name_Object : accepted "assert.sameValue(isConstructor(TypedArray.prototype.map),false);assert.throws(TypeError,()=>{let Object=new Uint8Array(1);new Object.map();});" = false := by kernel_rfl

theorem name_Array : accepted "assert.sameValue(isConstructor(TypedArray.prototype.map),false);assert.throws(TypeError,()=>{let Array=new Uint8Array(1);new Array.map();});" = false := by kernel_rfl

theorem name_isConstructor : accepted "assert.sameValue(isConstructor(TypedArray.prototype.map),false);assert.throws(TypeError,()=>{let isConstructor=new Uint8Array(1);new isConstructor.map();});" = false := by kernel_rfl

theorem name_arguments : accepted "assert.sameValue(isConstructor(TypedArray.prototype.map),false);assert.throws(TypeError,()=>{let arguments=new Uint8Array(1);new arguments.map();});" = false := by kernel_rfl

theorem name_eval : accepted "assert.sameValue(isConstructor(TypedArray.prototype.map),false);assert.throws(TypeError,()=>{let eval=new Uint8Array(1);new eval.map();});" = false := by kernel_rfl

theorem name_Uint8Array : accepted "assert.sameValue(isConstructor(TypedArray.prototype.map),false);assert.throws(TypeError,()=>{let Uint8Array=new Uint8Array(1);new Uint8Array.map();});" = false := by kernel_rfl

theorem name_assert : accepted "assert.sameValue(isConstructor(TypedArray.prototype.map),false);assert.throws(TypeError,()=>{let assert=new Uint8Array(1);new assert.map();});" = false := by kernel_rfl

theorem name_makeArray : accepted "assert.sameValue(isConstructor(TypedArray.prototype.map),false);assert.throws(TypeError,()=>{let makeArray=new Uint8Array(1);new makeArray.map();});" = false := by kernel_rfl

theorem name_copyIntoArrayBuffer : accepted "assert.sameValue(isConstructor(TypedArray.prototype.map),false);assert.throws(TypeError,()=>{let copyIntoArrayBuffer=new Uint8Array(1);new copyIntoArrayBuffer.map();});" = false := by kernel_rfl

end JsProof.Test262.TypedArrayConstructors.Boundary

#print axioms JsProof.Test262.TypedArrayConstructors.Boundary.missing_probe
#print axioms JsProof.Test262.TypedArrayConstructors.Boundary.missing_attempt
#print axioms JsProof.Test262.TypedArrayConstructors.Boundary.wrong_type
#print axioms JsProof.Test262.TypedArrayConstructors.Boundary.wrong_helper
#print axioms JsProof.Test262.TypedArrayConstructors.Boundary.reassignment
#print axioms JsProof.Test262.TypedArrayConstructors.Boundary.argument_effect
#print axioms JsProof.Test262.TypedArrayConstructors.Boundary.callback_effect
#print axioms JsProof.Test262.TypedArrayConstructors.Boundary.line_break
#print axioms JsProof.Test262.TypedArrayConstructors.Boundary.cr_break
#print axioms JsProof.Test262.TypedArrayConstructors.Boundary.crlf_break
#print axioms JsProof.Test262.TypedArrayConstructors.Boundary.arg_line
#print axioms JsProof.Test262.TypedArrayConstructors.Boundary.separated_arrow
#print axioms JsProof.Test262.TypedArrayConstructors.Boundary.question_mark
#print axioms JsProof.Test262.TypedArrayConstructors.Boundary.wrong_computed
#print axioms JsProof.Test262.TypedArrayConstructors.Boundary.wrong_symbol
#print axioms JsProof.Test262.TypedArrayConstructors.Boundary.double_new
#print axioms JsProof.Test262.TypedArrayConstructors.Boundary.unknown_array
#print axioms JsProof.Test262.TypedArrayConstructors.Boundary.fake_ctor
#print axioms JsProof.Test262.TypedArrayConstructors.Boundary.too_large
#print axioms JsProof.Test262.TypedArrayConstructors.Boundary.negative
#print axioms JsProof.Test262.TypedArrayConstructors.Boundary.prefix_effect
#print axioms JsProof.Test262.TypedArrayConstructors.Boundary.trailing
#print axioms JsProof.Test262.TypedArrayConstructors.Boundary.extra
#print axioms JsProof.Test262.TypedArrayConstructors.Boundary.leading_zero
#print axioms JsProof.Test262.TypedArrayConstructors.Boundary.long_args
#print axioms JsProof.Test262.TypedArrayConstructors.Boundary.invalid_rhs
#print axioms JsProof.Test262.TypedArrayConstructors.Boundary.arrow_wrong
#print axioms JsProof.Test262.TypedArrayConstructors.Boundary.dynamic_symbol
#print axioms JsProof.Test262.TypedArrayConstructors.Boundary.name_TypedArray
#print axioms JsProof.Test262.TypedArrayConstructors.Boundary.name_Symbol
#print axioms JsProof.Test262.TypedArrayConstructors.Boundary.name_Object
#print axioms JsProof.Test262.TypedArrayConstructors.Boundary.name_Array
#print axioms JsProof.Test262.TypedArrayConstructors.Boundary.name_isConstructor
#print axioms JsProof.Test262.TypedArrayConstructors.Boundary.name_arguments
#print axioms JsProof.Test262.TypedArrayConstructors.Boundary.name_eval
#print axioms JsProof.Test262.TypedArrayConstructors.Boundary.name_Uint8Array
#print axioms JsProof.Test262.TypedArrayConstructors.Boundary.name_assert
#print axioms JsProof.Test262.TypedArrayConstructors.Boundary.name_makeArray
#print axioms JsProof.Test262.TypedArrayConstructors.Boundary.name_copyIntoArrayBuffer
