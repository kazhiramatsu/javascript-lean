import JSourceReadText

/-! The intervening operator extensions cannot manufacture text.
    The only extra value token here is a decimal BigInt. -/

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Values Test262

variable {c : Char} {cs tail : List Char} {word : Text} {width : Nat}
  {line : Bool} {ts rev : Lex.Tokens} {n pos : Nat}

theorem StringGet.frame_text (read : FrameScan.atom line c cs = some (.text word,width,tail)) :
    Text.Valid word := by
  rw [FrameScan.atom.eq_def] at read
  split at read <;>
    first | exact StringGet.line_text read | cases read | split at read <;> cases read

theorem StringGet.accessor_text (read : AccessorScan.atom line c cs = some (.text word,width,tail)) :
    Text.Valid word := by
  rw [AccessorScan.atom.eq_def] at read
  split at read <;> first | exact StringGet.frame_text read | cases read

theorem StringGet.view_text (read : DataViewScan.atom line c cs = some (.text word,width,tail)) :
    Text.Valid word := by
  rw [DataViewScan.atom.eq_def] at read
  split at read
  · split at read <;> cases read
  split at read
  · next token got =>
      cases read
      exact StringGet.accessor_text got
  · change (do
      guard (digit c)
      let (s,rest) := ArrayScan.ident cs
      let 'n' :: rev := s.reverse | none
      guard (rev.all digit && (c != '0' || rev.isEmpty))
      let chars := c :: rev.reverse
      let count := chars.foldl (fun n d => n*10 + (d.toNat - 48)) 0
      return (.bigint (Int.ofNat count),chars.length + 1,rest) :
      Option (Lex.Kind × Nat × List Char)) = _ at read
    obtain ⟨_,_,read⟩ := Objects.Assign.bind_some_iff.mp read
    dsimp only at read
    split at read
    · obtain ⟨_,_,read⟩ := Objects.Assign.bind_some_iff.mp read
      cases read
    · cases read

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringGet.frame_text
#print axioms JsProof.JSCert.Source.StringGet.accessor_text
#print axioms JsProof.JSCert.Source.StringGet.view_text
