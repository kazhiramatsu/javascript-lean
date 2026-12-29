import Test262Reflexivity
import Test262ArraySortAdjust

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArraySortAdjust.Checks
open Objects Values



def accepts (s : String) :=
  match lexAll s with
  | .ok ts => (parse ts).any verify
  | .error _ => false




def loop (invoke : String) :=
  "for(let ctor of ctors){const rab=CreateResizableArrayBuffer(4*ctor.BYTES_PER_ELEMENT,"
  ++ "8*ctor.BYTES_PER_ELEMENT);const resizeTo=2*ctor.BYTES_PER_ELEMENT;"
  ++ "const fixedLength=new ctor(rab,0,4);const taFull=new ctor(rab,0);WriteUnsortedData(taFull);"
  ++ invoke ++ "ResizeAndCompare(rab,resizeTo));assert.compareArray(ToNumbers(taFull),[10,9]);}"

def reads (invoke : String) :=
  match lexAll (loop invoke) with
  | .ok ts => (readRow false ts).isSome
  | .error _ => false

example : reads "Array.prototype.sort.call(fixedLength," = true := by kernel_rfl
example : reads "fixedLength.sort(" = false := by kernel_rfl
example : reads "Array.prototype.sort.call(taFull," = false := by kernel_rfl

example : noDeletes true [10,9,8,7] :=
  sameCount (ys:=TypedSortAdjust.source) (List.Perm.refl _)
example : noDeletes false [7,8,9,10] :=
  sameCount (TypedSortAdjust.sorted false).same

#print axioms JsProof.Test262.ArraySortBorrow.captured
#print axioms JsProof.Test262.ArraySortAdjust.sameCount
#print axioms JsProof.Test262.ArraySortAdjust.run
#print axioms JsProof.Test262.ArraySortAdjust.passBoth
end JsProof.Test262.ArraySortAdjust.Checks
