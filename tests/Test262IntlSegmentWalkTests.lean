import Test262IntlSegmentWalk

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
namespace JsProof.Test262.IntlSegmentWalk.Checks
open Objects Values
open Intl.SegmentWalk
open Intl.Options (ascii)

def spans : List Piece := [⟨0xd83d,[0xde00],true⟩,⟨0x78,[0x301],false⟩]
def expanded := [0xd83d,0xde00,0x78,0x301]
example : Correct .word expanded spans := correct _ _ _ rfl
example : Correct .sentence [] [] := correct _ _ _ rfl
example : (next .word expanded (start spans)).2.index = 2 := rfl
example : containing .word expanded 1 0 spans = some ⟨[0xd83d,0xde00],0,expanded,some true⟩ := rfl
example : containing .word expanded 3 0 spans = some ⟨[0x78,0x301],2,expanded,some false⟩ := rfl
example : containing .grapheme expanded 3 0 spans = some ⟨[0x78,0x301],2,expanded,none⟩ := rfl
example : containing .grapheme expanded 4 0 spans = none := rfl
example : ¬ Spans expanded spans := by intro h;cases h

example : verify (.separate [105] [120] (ascii "ix:xi:")) = true := by kernel_rfl
example : verify (.shared [97,98] (ascii "aaab:babb:")) = true := by kernel_rfl
example : verify (.mixed [97,98] (ascii "a:b:a:b:")) = true := by kernel_rfl
example : verify (.mixed [97,98] (ascii "a:b:")) = false := by kernel_rfl
example : verify (.shared [] []) = false := by kernel_rfl
example : verify (.shared [0xd83d] [0xd83d,0xd83d,58]) = false := by kernel_rfl

def source (v : String) :=
  "const segmenter=new Intl.Segmenter();const input='Q';const segments=segmenter.segment(input);" ++
  "let result='';for(let v1 of segments){for(let v2 of segments){result+=v1.segment;result+=" ++
  v ++ ".segment;}result+=':';}assert.sameValue('QQ:',result);"

def accepted (s : String) :=
  match lexAll s with
  | .ok t => (parse t).any verify
  | _ => false

example : accepted (source "v2") = true := by kernel_rfl
example : accepted (source "v1") = false := by kernel_rfl
example : accepted (source "v2" ++ "1;") = false := by kernel_rfl

end JsProof.Test262.IntlSegmentWalk.Checks

#print axioms JsProof.Test262.IntlSegmentWalk.passBoth
#print axioms JsProof.Test262.IntlSegmentWalk.verified
#print axioms JsProof.Objects.Intl.SegmentWalk.drained
#print axioms JsProof.Objects.Intl.SegmentWalk.advances
#print axioms JsProof.Objects.Intl.SegmentWalk.unique
#print axioms JsProof.Objects.Intl.SegmentWalk.correct
