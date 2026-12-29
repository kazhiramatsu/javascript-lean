import Test262Reflexivity
import Test262TypedMixedSetStage

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedMixedSet.Checks
open Objects Values

def demo : Input := ⟨(List.range 8).map fun i => .number (.ofNat (i+2)),.number (.ofNat 21),1⟩

def f64Formula : Program :=
  ⟨⟨[⟨"Float64Array",[.number (.signed false 4611686019528916992),.number (.ofNat 21),
    .number (.ofNat 2),.number (.ofNat 5),.number (.ofNat 6),.number (.ofNat 7),
    .number (.ofNat 8),.number (.ofNat 9)]⟩],[]⟩,demo⟩
example : check f64Formula .float64 true = true := by kernel_rfl

-- On this layout the first write overwrites the second source Float32
-- value. The accepted destination still contains its pre-write value.
def numbers (xs : List Nat) := xs.map fun i => Datum.number (.ofNat i)
def overlap (seen : Nat) : Program :=
  let row : Entry := ⟨"Uint32Array",numbers [1101529088,21,seen,2,3,4,5,6]⟩
  ⟨⟨[row],[row]⟩,⟨numbers [0,1065353216,7,2,3,4,5,6],.number (.ofNat 21),1⟩⟩

example : check (overlap 1) .uint32 true = true := by kernel_rfl
example : check (overlap 0) .uint32 true = false := by kernel_rfl
example : check (overlap 1) .uint32 false = true := by kernel_rfl

example : check f64Formula .float64 false = false := by kernel_rfl
example : check f64Formula .float32 true = false := by kernel_rfl
example : candidate { demo with index := 7 } = false := by kernel_rfl
example : candidate { demo with assigned := .number .nan } = false := by kernel_rfl
example : unique [⟨"Float16Array",[]⟩,⟨"Float16Array",[]⟩] = false := by kernel_rfl
example : (Read.table [.entry ⟨"Int8Array",[]⟩ false,.entry ⟨"Int32Array",[]⟩ false,.stop]).isSome =
    false := by kernel_rfl
example : readPiece "const isLittleEndian=new Uint8Array(new Uint16Array([1]).buffer)[0]!==0;" =
    some .probe := by kernel_rfl
example : (readPiece "const isLittleEndian=new Uint8Array(new Uint16Array([1]).buffer)[0]===0;").isSome =
    false := by kernel_rfl
example : (readPiece "Uint8Array:['0',1,2],").isSome = false := by kernel_rfl
example : readPiece "Float64Array:[1.0000002095188384]," =
    some (.entry ⟨"Float64Array",[.number (.signed false 4607182419743606371)]⟩ true) := by kernel_rfl
def command := "testWithTypedArrayConstructors(function(TA,makeCtorArg){\nvar other = TA===Float32Array ? Float64Array : Float32Array;\nvar sample = new TA(makeCtorArg([2,3,4,5,6,7,8,9]));\nvar src = new other(sample.buffer,0,2);\nsrc[0] = 21;\nvar result = sample.set(src,1);\nassert.compareArray(sample,expected[TA.name]);\nassert.sameValue(result,undefined);},null,null,[\"immutable\"]);"
example : readPiece command = some (.body demo) := by kernel_rfl

#print axioms JsProof.Test262.TypedMixedSet.Staged.passBoth
#print axioms JsProof.Test262.TypedMixedSet.Endian.detected
#print axioms JsProof.Test262.TypedMixedSet.assigned
#print axioms JsProof.Test262.TypedMixedSet.ran
#print axioms JsProof.Test262.TypedMixedSet.snapshot
end JsProof.Test262.TypedMixedSet.Checks
