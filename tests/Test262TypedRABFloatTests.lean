import Test262Reflexivity
import Test262TypedRABFloat

set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedRABFloat.Checks
open Objects

def accepts (source : String) : Bool :=
  match lexAll source with
  | .error _ => false
  | .ok ts => (parse ts).any verify

example : accepts "for (let ctor of floatCtors) {  const rab = CreateResizableArrayBuffer(2 * ctor.BYTES_PER_ELEMENT, 8 * ctor.BYTES_PER_ELEMENT);  const lengthTracking = new ctor(rab);  lengthTracking[0] = NaN;  lengthTracking[1] = -Infinity;  lengthTracking[2] = Infinity;  assert(lengthTracking.includes(NaN));  assert.sameValue(lengthTracking.indexOf(NaN), -1);  assert.sameValue(lengthTracking.lastIndexOf(-Infinity), 1);  assert(!lengthTracking.includes(Infinity)); }" = true := by kernel_rfl
example : accepts "for (let ctor of floatCtors) {  const rab = CreateResizableArrayBuffer(2 * ctor.BYTES_PER_ELEMENT, 8 * ctor.BYTES_PER_ELEMENT);  const lengthTracking = new ctor(rab);  lengthTracking[0] = NaN;  lengthTracking[1] = -Infinity;  lengthTracking[2] = Infinity;  assert(lengthTracking.includes(NaN));  assert.sameValue(lengthTracking.indexOf(NaN), 0);  assert.sameValue(lengthTracking.lastIndexOf(-Infinity), 1);  assert(!lengthTracking.includes(Infinity)); }" = false := by kernel_rfl
example : accepts "for (let ctor of floatCtors) {  const rab = CreateResizableArrayBuffer(2 * ctor.BYTES_PER_ELEMENT, 8 * ctor.BYTES_PER_ELEMENT);  const lengthTracking = new ctor(rab);  lengthTracking[0] = NaN;  lengthTracking[1] = -Infinity;  lengthTracking[2] = Infinity;  assert(lengthTracking.includes(NaN));  assert.sameValue(lengthTracking.indexOf(NaN), -1);  assert.sameValue(lengthTracking.lastIndexOf(-Infinity), 1);  assert(lengthTracking.includes(Infinity)); }" = false := by kernel_rfl
example : accepts "for (let ctor of floatCtors) {  const rab = CreateResizableArrayBuffer(2 * ctor.BYTES_PER_ELEMENT, 8 * ctor.BYTES_PER_ELEMENT);  const lengthTracking = new ctor(rab);  lengthTracking[0] = -Infinity;  lengthTracking[1] = -Infinity;  lengthTracking[2] = Infinity;  assert(lengthTracking.includes(NaN));  assert.sameValue(lengthTracking.indexOf(NaN), -1);  assert.sameValue(lengthTracking.lastIndexOf(-Infinity), 1);  assert(!lengthTracking.includes(Infinity)); }" = false := by kernel_rfl
example : accepts "for (let ctor of ctors) {  const rab = CreateResizableArrayBuffer(2 * ctor.BYTES_PER_ELEMENT, 8 * ctor.BYTES_PER_ELEMENT);  const lengthTracking = new ctor(rab);  lengthTracking[0] = NaN;  lengthTracking[1] = -Infinity;  lengthTracking[2] = Infinity;  assert(lengthTracking.includes(NaN));  assert.sameValue(lengthTracking.indexOf(NaN), -1);  assert.sameValue(lengthTracking.lastIndexOf(-Infinity), 1);  assert(!lengthTracking.includes(Infinity)); }" = false := by kernel_rfl

open IteratorFloat (item)

theorem nan :
    ArraySearch.equal .includes (item .nan) (item .nan) = true ∧
    ArraySearch.equal .indexOf (item .nan) (item .nan) = false ∧
    ArraySearch.equal .lastIndexOf (item .nan) (item .nan) = false := ⟨rfl,rfl,rfl⟩

theorem signedZero :
    ArraySearch.equal .includes (item .posZero) (item .negZero) = true ∧
    ArraySearch.equal .indexOf (item .posZero) (item .negZero) = true ∧
    ArraySearch.equal .lastIndexOf (item .posZero) (item .negZero) = true := ⟨rfl,rfl,rfl⟩

#print axioms JsProof.Test262.TypedRABFloat.passBoth
#print axioms JsProof.Test262.TypedRABFloat.Checks.nan
#print axioms JsProof.Test262.TypedRABFloat.Checks.signedZero

end JsProof.Test262.TypedRABFloat.Checks
