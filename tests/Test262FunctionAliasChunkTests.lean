import Test262FunctionAliasChunk
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 16000

namespace JsProof.Test262.FunctionAlias.Chunk.Tests

def left : Piece := ⟨"  (",3,false,[⟨.lp,false⟩],true⟩

def right : Piece := ⟨"   )",4,false,[⟨.rp,true⟩],false⟩

theorem leading : left.Verified false := by
  unfold Piece.Verified
  kernel_rfl

theorem trailing : right.Finished left.next := by
  unfold Piece.Finished
  kernel_rfl

theorem exact_line : lex "  (\n   )" = .ok [⟨.lp,false⟩,⟨.rp,true⟩] :=
  lexical (Piece.join leading (Piece.endOfInput trailing))

theorem wrong_flag : (decide (right.tokens = [⟨.rp,false⟩])) = false := by kernel_rfl

theorem bad_gap : block 2 false (bytes left.text) = some ([],false,['(']) := by kernel_rfl

theorem literal : block 1 true (bytes "'  '") = some ([⟨.str [32,32],true⟩],false,[]) :=
  by kernel_rfl

end JsProof.Test262.FunctionAlias.Chunk.Tests

#print axioms JsProof.Test262.FunctionAlias.Chunk.bytes_append
#print axioms JsProof.Test262.FunctionAlias.Chunk.blank_piece
#print axioms JsProof.Test262.FunctionAlias.Chunk.newline_piece
#print axioms JsProof.Test262.FunctionAlias.Chunk.block
#print axioms JsProof.Test262.FunctionAlias.Chunk.combine
#print axioms JsProof.Test262.FunctionAlias.Chunk.scan_extra
#print axioms JsProof.Test262.FunctionAlias.Chunk.Piece
#print axioms JsProof.Test262.FunctionAlias.Chunk.Piece.next
#print axioms JsProof.Test262.FunctionAlias.Chunk.Piece.feed
#print axioms JsProof.Test262.FunctionAlias.Chunk.Piece.gap
#print axioms JsProof.Test262.FunctionAlias.Chunk.Piece.before
#print axioms JsProof.Test262.FunctionAlias.Chunk.Scanned
#print axioms JsProof.Test262.FunctionAlias.Chunk.Piece.Verified
#print axioms JsProof.Test262.FunctionAlias.Chunk.Piece.Finished
#print axioms JsProof.Test262.FunctionAlias.Chunk.Piece.boundary
#print axioms JsProof.Test262.FunctionAlias.Chunk.Piece.join
#print axioms JsProof.Test262.FunctionAlias.Chunk.Piece.endOfInput
#print axioms JsProof.Test262.FunctionAlias.Chunk.lexical
#print axioms JsProof.Test262.FunctionAlias.Chunk.Tests.left
#print axioms JsProof.Test262.FunctionAlias.Chunk.Tests.right
#print axioms JsProof.Test262.FunctionAlias.Chunk.Tests.leading
#print axioms JsProof.Test262.FunctionAlias.Chunk.Tests.trailing
#print axioms JsProof.Test262.FunctionAlias.Chunk.Tests.exact_line
#print axioms JsProof.Test262.FunctionAlias.Chunk.Tests.wrong_flag
#print axioms JsProof.Test262.FunctionAlias.Chunk.Tests.bad_gap
#print axioms JsProof.Test262.FunctionAlias.Chunk.Tests.literal
