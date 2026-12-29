import Test262Reflexivity
import Test262ArraySortAbort

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArraySortAbort.Checks
open Objects Values
open Assignments (ascii)
def inspect : Observers := ⟨⟨7,5⟩,⟨4,7⟩,⟨1,9⟩,[7,4,1]⟩
def sparse : ArraySortHooks.Program := ⟨ascii "2",ascii "read",.number (.ofNat 9),ascii "set ",[some .undef,some (.number (.ofNat 4)),none,some (.number (.ofNat 6)),none,some (.number (.ofNat 7))],[.field true (some 0) (.text (ascii "read")),.field true (some 1) (.text (ascii "stop")),.field true none (.number (.ofNat 2)),.member false (ascii "2") true,.member true (ascii "2") false]⟩

def approves (s : String) : Bool :=
  match lexAll s with
  | .ok t => (parse t).any (verify false)
  | _ => false

example : approves "assert.throws(Test262Error,()=>{var myComparefn=function(x,y){throw new Test262Error();}\nvar x=[5,8];x.sort(myComparefn);});" = true := by kernel_rfl
example : approves "assert.throws(Test262Error,()=>{var myComparefn=function(x,y){throw new Test262Error();}var x=[5,8];x.sort(myComparefn);});" = false := by kernel_rfl
example : verify true (.borrowed inspect)=true := by kernel_rfl
example : verify true (.borrowed {inspect with expected:=[7,1,4]})=false := by kernel_rfl
example : verify false (.borrowed inspect)=false := by kernel_rfl
example : verify false (.repeated ⟨false,false,[7,8,9],1⟩)=true := by kernel_rfl
example : verify false (.repeated ⟨false,true,[7,8,9],1⟩)=false := by kernel_rfl
example : verify false (.repeated ⟨false,false,[7,8,9],2⟩)=false := by kernel_rfl
example : verify false (.inherited sparse (ascii "stop"))=true := by kernel_rfl
example : verify false (.inherited sparse (ascii "continue"))=false := by kernel_rfl

#print axioms JsProof.Test262.ArraySortAbort.passBoth
#print axioms JsProof.Test262.ArraySortAbort.scheduled
#print axioms JsProof.Test262.ArraySortAbort.no_empty
#print axioms JsProof.Test262.ArraySortAbort.readAbort
#print axioms JsProof.Objects.ArraySort.Abort.Large.stops
end JsProof.Test262.ArraySortAbort.Checks
