import Test262Reflexivity
import Test262UsingOrder

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.UsingOrder.Checks
open Objects Values






def mixed : Program :=
  ⟨true,.async,.sync,some .sync,["resource2","resource3","resource1"],some 3,
    [(0,"resource1"),(1,"resource3"),(2,"resource2")]⟩

def pair : Program :=
  ⟨false,.sync,.sync,none,["resource2","resource1"],none,
    [(0,"resource1"),(1,"resource2")]⟩

example : verify true mixed = true := by kernel_rfl
example : verify false pair = true := by kernel_rfl
example : verify false {pair with pairs:=[(0,"resource2")]} = false := by kernel_rfl
example : verify false {pair with lengthCheck:=some 1} = false := by kernel_rfl
example : verify false {pair with first:=.async} = false := by kernel_rfl
example : verify false mixed = false := by kernel_rfl

def entered (s : String) :=
  match lexAll s with
  | .ok ts => (Read.many true false ts).map Prod.fst
  | _ => none

example : entered "{await using r1=resource2,r2=resource1;}" =
  some ["resource2","resource1"] := by kernel_rfl
example : entered "{await using r1=resource1,r1=resource2;}" = none := by kernel_rfl
example : entered "{await using r1=resource1; await\nusing r2=resource2;}" = none := by kernel_rfl
#print axioms JsProof.Test262.UsingRun.Disposed.synchronous
#print axioms JsProof.Test262.UsingRun.Disposed.asynchronous
#print axioms JsProof.Test262.UsingRun.exited
#print axioms JsProof.Test262.UsingOrder.passBoth
end JsProof.Test262.UsingOrder.Checks
