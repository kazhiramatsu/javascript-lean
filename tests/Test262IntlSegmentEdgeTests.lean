import Test262IntlSegmentEdge

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
namespace JsProof.Test262.IntlSegmentEdge.Tests
open Values Objects Intl.SegmentWalk

def grouped : List Piece := [⟨0xd83c,[0xdf3e],false⟩]
def two : List Piece := [⟨0x5a,[0x380],false⟩,⟨0x2f,[0x2f],true⟩]
example : Single .grapheme [0xd83c,0xdf3e] grouped := single _ _ _ rfl rfl
example : Split .word [0x5a,0x380,0x2f,0x2f] two := splitAtEnds _ _ _ (by decide) rfl
example : ¬ Shape true grouped := by intro h; exact Nat.not_le_of_gt (by decide : 1 < 2) h
example : verify ⟨true,[[0x31]]⟩ = false := rfl
example : verify ⟨false,[[0xd800],[0xdc00]]⟩ = true := by kernel_rfl
example : verify ⟨false,[[]]⟩ = false := rfl
example : verify ⟨true,[[0xd802,0xdc10],[0xd800,0xd800]]⟩ = true := by kernel_rfl

def last (mid : String) :=
  "let msg=`granularity: ${granularity} input: ${input}`;const first=segment.containing(0);" ++
  "assert.sameValue(0,first.index,`${msg} containing(0) index`);" ++
  "assert.sameValue(input,first.input,`${msg} containing(0) input`);" ++
  "assert.sameValue(false,first.segment==input,`${msg} containing(0) segment`);" ++
  "const last=segment.containing(input.length-1);msg+=` containing(${input.length - 1}) `" ++ mid ++
  "assert.sameValue(true,last.index>0,`${msg} index > 0`);" ++
  "assert.sameValue(true,last.index<input.length,`${msg} index`);" ++
  "assert.sameValue(input,last.input,`${msg} input`);" ++
  "assert.sameValue(false,last.segment==input,`${msg} segment`);"

def ok (mid : String) :=
  match lexAll (last mid) with
  | .ok ts => (endpoints ts).any List.isEmpty
  | _ => false

example : ok " /*\n*/ " = true := by kernel_rfl
example : ok " /**/ " = false := by kernel_rfl
example : (lexAll "a===b").isOk = false := by kernel_rfl
end JsProof.Test262.IntlSegmentEdge.Tests

#print axioms JsProof.Test262.IntlSegmentEdge.passBoth
#print axioms JsProof.Test262.IntlSegmentEdge.verified
#print axioms JsProof.Test262.IntlSegmentEdge.inhabited
#print axioms JsProof.Objects.Intl.SegmentWalk.single
#print axioms JsProof.Objects.Intl.SegmentWalk.splitAtEnds
