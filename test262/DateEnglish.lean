namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def proposal : DateEnglishChunks := dateEnglishSnapshot% "Case0.body"
def body := proposal.c0.before (proposal.c1.before (proposal.c2.before (proposal.c3.before (proposal.c4.before (proposal.c5.before (proposal.c6.before (proposal.c7.text)))))))
def tokens := proposal.c0.tokens ++ (proposal.c1.tokens ++ (proposal.c2.tokens ++ (proposal.c3.tokens ++ (proposal.c4.tokens ++ (proposal.c5.tokens ++ (proposal.c6.tokens ++ (proposal.c7.tokens)))))))

theorem bind : raw = header ++ body := by kernel_rfl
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
theorem lex : FunctionAlias.lex body = .ok tokens :=
  FunctionAlias.Chunk.lexical (FunctionAlias.Chunk.Piece.join b0
    (FunctionAlias.Chunk.Piece.join b1
    (FunctionAlias.Chunk.Piece.join b2
    (FunctionAlias.Chunk.Piece.join b3
    (FunctionAlias.Chunk.Piece.join b4
    (FunctionAlias.Chunk.Piece.join b5
    (FunctionAlias.Chunk.Piece.join b6
    (FunctionAlias.Chunk.Piece.endOfInput b7))))))))
theorem parse : DateEnglish.parse tokens = some proposal.program := by kernel_rfl
def remaining1 := proposal.program.drop 3
def remaining2 := remaining1.drop 3
def remaining3 := remaining2.drop 3
theorem check0 : DateEnglish.check (proposal.program.take 3) = true := by kernel_rfl
theorem check1 : DateEnglish.check (remaining1.take 3) = true := by kernel_rfl
theorem check2 : DateEnglish.check (remaining2.take 3) = true := by kernel_rfl
theorem check3 : DateEnglish.check remaining3 = true := by kernel_rfl
theorem evaluated : DateEnglish.check proposal.program = true :=
  DateEnglish.join 3 check0 (DateEnglish.join 3 check1 (DateEnglish.join 3 check2 check3))
theorem proved : ∀ strict, DateEnglish.Pass strict (script strict raw) :=
  DateEnglish.pass bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
