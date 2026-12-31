namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def proposal : FunctionNameEditsChunks := functionNameEditsSnapshot% "Case0.body"
def body := proposal.c0.before (proposal.c1.before (proposal.c2.before (proposal.c3.before (proposal.c4.before (proposal.c5.before (proposal.c6.before (proposal.c7.text)))))))
def tokens := proposal.c0.tokens ++ (proposal.c1.tokens ++ (proposal.c2.tokens ++ (proposal.c3.tokens ++ (proposal.c4.tokens ++ (proposal.c5.tokens ++ (proposal.c6.tokens ++ (proposal.c7.tokens)))))))

theorem comment : headerOK header = true := by kernel_rfl
theorem b0 : proposal.c0.Verified false := by
  unfold FunctionAlias.Chunk.Piece.Verified
  kernel_rfl
theorem b1 : proposal.c1.Verified proposal.c0.next := by
  unfold FunctionAlias.Chunk.Piece.Verified
  kernel_rfl
theorem b2 : proposal.c2.Verified proposal.c1.next := by
  unfold FunctionAlias.Chunk.Piece.Verified
  kernel_rfl
theorem b3 : proposal.c3.Verified proposal.c2.next := by
  unfold FunctionAlias.Chunk.Piece.Verified
  kernel_rfl
theorem b4 : proposal.c4.Verified proposal.c3.next := by
  unfold FunctionAlias.Chunk.Piece.Verified
  kernel_rfl
theorem b5 : proposal.c5.Verified proposal.c4.next := by
  unfold FunctionAlias.Chunk.Piece.Verified
  kernel_rfl
theorem b6 : proposal.c6.Verified proposal.c5.next := by
  unfold FunctionAlias.Chunk.Piece.Verified
  kernel_rfl
theorem b7 : proposal.c7.Finished proposal.c6.next := by
  unfold FunctionAlias.Chunk.Piece.Finished
  kernel_rfl
theorem pieces : FunctionAlias.lex body = .ok tokens :=
  FunctionAlias.Chunk.lexical (FunctionAlias.Chunk.Piece.join b0
    (FunctionAlias.Chunk.Piece.join b1
    (FunctionAlias.Chunk.Piece.join b2
    (FunctionAlias.Chunk.Piece.join b3
    (FunctionAlias.Chunk.Piece.join b4
    (FunctionAlias.Chunk.Piece.join b5
    (FunctionAlias.Chunk.Piece.join b6
    (FunctionAlias.Chunk.Piece.endOfInput b7))))))))
theorem parsed : FunctionNameEdits.parse tokens = some proposal.program := by kernel_rfl
theorem evaluated : FunctionNameEdits.check proposal.program = true := by kernel_rfl
def literal := include_str "Case0.body"
theorem s3 : proposal.c6.before proposal.c7.text = proposal.s3 := by kernel_rfl
theorem s2 : proposal.c4.before (proposal.c5.before proposal.s3) = proposal.s2 := by kernel_rfl
theorem s1 : proposal.c2.before (proposal.c3.before proposal.s2) = proposal.s1 := by kernel_rfl
theorem s0 : proposal.c0.before (proposal.c1.before proposal.s1) = literal := by kernel_rfl
theorem source : raw = header ++ literal := by kernel_rfl
theorem bind : raw = header ++ body := by
  rw [body,s3,s2,s1,s0]
  exact source
theorem plain : FunctionNameEdits.plain literal = true := by kernel_rfl
theorem spelling : FunctionNameEdits.plain body = true := by
  rw [body,s3,s2,s1,s0]
  exact plain
theorem lex : FunctionNameEdits.lexAll body = .ok tokens :=
  FunctionNameEdits.lexed spelling pieces
theorem proved : FunctionNameEdits.Pass false (script false raw) :=
  FunctionNameEdits.pass bind comment lex parsed evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
