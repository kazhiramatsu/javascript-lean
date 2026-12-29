import Test262TypedChangeKind
import Test262Reflexivity

/-!
Controls for constructor shadowing and an inconsistent method.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedChangeKind
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedChangeKind.edited
#print axioms JsProof.Test262.TypedChangeKind.samePrototype
#print axioms JsProof.Test262.TypedChangeKind.verified
#print axioms JsProof.Test262.TypedChangeKind.passBoth

def probe (s : String) := match lexAll s with
  | .ok ts => (parse ts).any verify
  | _ => false

theorem hidden : probe "testWithTypedArrayConstructors((TA,makeCtorArg)=>{var ta=new TA(makeCtorArg([6,1]));ta.constructor=TA===Uint8Array?Int32Array:Uint8Array;assert.sameValue(Object.getPrototypeOf(ta.with(1,4)),TA.prototype);ta=new TA(makeCtorArg([6,1]));ta.constructor={[Symbol.species]:TA===Uint8Array?Int32Array:Uint8Array,};assert.sameValue(Object.getPrototypeOf(ta.with(1,4)),TA.prototype);ta=new TA(makeCtorArg([6,1]));Object.defineProperty(ta,'constructor',{get(){throw new Test262Error('bad');}});ta.with(1,4);});" = true := by kernel_rfl
theorem differentMethod : probe "testWithTypedArrayConstructors((TA,makeCtorArg)=>{var ta=new TA(makeCtorArg([6,1]));ta.constructor=TA===Uint8Array?Int32Array:Uint8Array;assert.sameValue(Object.getPrototypeOf(ta.toReversed()),TA.prototype);ta=new TA(makeCtorArg([6,1]));ta.constructor={[Symbol.species]:TA===Uint8Array?Int32Array:Uint8Array,};assert.sameValue(Object.getPrototypeOf(ta.with(1,4)),TA.prototype);ta=new TA(makeCtorArg([6,1]));Object.defineProperty(ta,'constructor',{get(){throw new Test262Error('bad');}});ta.with(1,4);});" = false := by kernel_rfl
theorem noASI : probe "testWithTypedArrayConstructors((TA,makeCtorArg)=>{var ta=new TA(makeCtorArg([6,1]));ta.constructor=TA===Uint8Array?Int32Array:Uint8Array;assert.sameValue(Object.getPrototypeOf(ta.with(1,4)),TA.prototype);ta=new TA(makeCtorArg([6,1]));ta.constructor={[Symbol.species]:TA===Uint8Array?Int32Array:Uint8Array,};assert.sameValue(Object.getPrototypeOf(ta.with(1,4)),TA.prototype);ta=new TA(makeCtorArg([6,1]));Object.defineProperty(ta,'constructor',{get(){throw\nnew Test262Error('bad');}});ta.with(1,4);});" = false := by kernel_rfl



#print axioms JsProof.Test262.TypedChangeKind.hidden
#print axioms JsProof.Test262.TypedChangeKind.differentMethod
#print axioms JsProof.Test262.TypedChangeKind.noASI
end JsProof.Test262.TypedChangeKind
