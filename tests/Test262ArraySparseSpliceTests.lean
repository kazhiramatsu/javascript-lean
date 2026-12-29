import Test262Reflexivity
import Test262ArraySparseSpliceStage

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArraySparseSplice.Checks
open Objects Values




open Assignments (ascii)
def sample : Program :=
  ⟨ascii "A",ascii "B",⟨53,false,8⟩,⟨53,false,10⟩,⟨53,true,1⟩,
   ["source.[[Get]]:length","source.[[Get]]:constructor",
    "source.[[Has]]:0","source.[[Get]]:0","target.[[DefineProperty]]:0","source.[[Has]]:1",
    "source.[[Has]]:2","source.[[Get]]:2","target.[[DefineProperty]]:2"].map ascii⟩

theorem keeps_partial : Passed sample := sound (by kernel_rfl)

-- A present but empty string makes the Reflect.get result falsy.
example : verify {sample with first:=[]} = false := by kernel_rfl
example : verify {sample with last:=[]} = false := by kernel_rfl
example : verify {sample with want:=⟨53,true,0⟩} = false := by kernel_rfl

def lookup (r : String) :=
  "has(t,pk,r){traps.push(`source.[[Has]]:${String(pk)}`);return Reflect.get(t,pk," ++ r ++ ");},"

example : readPiece (lookup "r") = some .presence := by kernel_rfl
example : readPiece (lookup "t") = none := by kernel_rfl

def guardTarget (op : String) :=
  "defineProperty(t,pk,desc){traps.push(`target.[[DefineProperty]]:${String(pk)}`);if(pk==='0'" ++
  op ++ "pk==='1')return Reflect.defineProperty(t,pk,desc);throw new StopSplice();}}));"

example : readPiece (guardTarget "||") = some .define := by kernel_rfl
example : readPiece (guardTarget "&&") = none := by kernel_rfl
example : readPiece "get(t,pk,r){traps.push(`source.[[Get]]:${String(pk)}`);if(pk==='length')return 2**53+8;return Reflect.get(t,pk,r);}," =
    some (.length ⟨53,false,8⟩) := by kernel_rfl

#print axioms JsProof.Test262.ArraySparseSplice.Checks.keeps_partial
#print axioms JsProof.Test262.ArraySparseSplice.Staged.passBoth
#print axioms JsProof.Test262.ArraySparseSplice.missing_formal
#print axioms JsProof.Test262.ArraySparseSplice.raised
#print axioms JsProof.Test262.ArraySparseSplice.made
end JsProof.Test262.ArraySparseSplice.Checks
