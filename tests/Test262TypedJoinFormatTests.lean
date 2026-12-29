import Test262Reflexivity
import Test262TypedJoinFormatStage
import Test262TypedJoinFormatTie

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedJoinFormat.Checks
open Objects Values

def methods (r : Row) := (run r).map (fun s => (s.final.extra.map Prod.fst).reverse)

-- Array join, typed join, then the message addition with default hint.
example : methods ⟨.blank,true⟩ = some [2,2,1,2] := by kernel_rfl
example : methods ⟨.own [80],true⟩ = some [4,4,1,4] := by kernel_rfl
example : methods ⟨.fallback [80],true⟩ = some [5,5,5] := by kernel_rfl
example : methods ⟨.fallback [80],false⟩ = some [5,5] := by kernel_rfl
example : (run ⟨.primitive .undef,true⟩).map Steps.sep = some [44] := by kernel_rfl
example : (run ⟨.primitive .undef,true⟩).map Steps.label =
    some (Assignments.ascii "using: undefined") := by kernel_rfl
example : (run ⟨.primitive (.text (List.replicate 129 65)),false⟩).isSome = false := by kernel_rfl

example : check [.number .nan,.number .posInfinity,.number (.ofNat (2^53))] .float16 = true :=
  by kernel_rfl

example : readPiece "var expected=arr.map(function(_,i){return sample[i].toString();}).join();\nvar result=sample.join();\nassert.sameValue(result,expected);" = some .single := by kernel_rfl
example : readPiece "separator={toString:undefined,valueOf:function(){return \"p\";}};\nexpected=arr.map(function(_,i){return sample[i].toString();}).join(separator);\nresult=sample.join(separator);\nassert.sameValue(result,expected,\"using: \"+separator);" =
    some (.row ⟨.fallback [112],true⟩) := by kernel_rfl

example : (readPiece "var expected=arr.map(function(_,i){return /*\n*/ sample[i].toString();}).join();\nvar result=sample.join();\nassert.sameValue(result,expected);").isSome = false :=
  by kernel_rfl
example : (readPiece "var expected=arr.map(function(_,i){return arr[i].toString();}).join();\nvar result=sample.join();\nassert.sameValue(result,expected);").isSome = false :=
  by kernel_rfl
example : (readPiece "separator={toString:undefined,valueOf:function(){return\n\"p\";}};\nexpected=arr.map(function(_,i){return sample[i].toString();}).join(separator);\nresult=sample.join(separator);\nassert.sameValue(result,expected,\"using: \"+separator);").isSome = false :=
  by kernel_rfl

#print axioms JsProof.Test262.TypedJoinFormat.Staged.passBoth
#print axioms JsProof.Test262.TypedJoinFormat.Tie.ambiguous
#print axioms JsProof.Test262.TypedJoinFormat.Tie.input
#print axioms JsProof.Test262.TypedJoinFormat.Mapping.mapped
#print axioms JsProof.Test262.TypedJoinFormat.described
#print axioms JsProof.Test262.TypedJoinFormat.matched
end JsProof.Test262.TypedJoinFormat.Checks
