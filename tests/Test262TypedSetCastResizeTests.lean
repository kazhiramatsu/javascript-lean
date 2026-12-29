import Test262Reflexivity
import Test262TypedSetCastResize

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedSetCastResize.Checks
open Objects Values

def accepts (source : String) : Bool :=
  match lexAll source with
  | .error _ => false
  | .ok ts => (parse ts).any verify


def source := "var rab=new ArrayBuffer(3,{maxByteLength:7});\nvar typedArray=new Int8Array(rab);\nvar log=[];\nvar growNumber=0\nvar grow={valueOf(){log.push('grow');rab.resize(rab.byteLength+1);return --growNumber;}};\nvar shrinkNumber=0;\nvar shrink={valueOf(){log.push('shrink');rab.resize(rab.byteLength-1);return ++shrinkNumber;}};\nvar array={get length(){return 3;},0:shrink,1:shrink,2:grow,}\ntypedArray.set(array);\nassert.compareArray(log,['shrink','shrink','grow',]);\nassert.compareArray(typedArray,[1,0]);"
example : accepts source = true := by kernel_rfl

def program : Program := ⟨3,7,3,[.shrink,.shrink,.grow],
  [.text (Assignments.ascii "shrink"),.text (Assignments.ascii "shrink"),.text (Assignments.ascii "grow")],
  [.number (.ofNat 1),.number .posZero]⟩

example : verify {program with result:=[.number (.ofNat 1),.number (.ofNat 2)]} = false := by kernel_rfl
example : verify {program with cells:=[.grow,.shrink,.shrink]} = false := by kernel_rfl
example : verify {program with size:=2} = false := by kernel_rfl
example : verify {program with maximum:=2} = false := by kernel_rfl

#print axioms JsProof.Test262.TypedSetCastResize.passBoth
#print axioms JsProof.Test262.TypedSetCastResize.changed
#print axioms JsProof.Test262.TypedSetCastResize.converted
#print axioms JsProof.Test262.TypedSetCastResize.indexed
end JsProof.Test262.TypedSetCastResize.Checks
