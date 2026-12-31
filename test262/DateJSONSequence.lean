namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def proposal : DateJSONSequenceChunks := dateJSONSequenceSnapshot% "Case0.body"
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
theorem lex : FunctionAlias.lex body = .ok tokens :=
  FunctionAlias.Chunk.lexical (FunctionAlias.Chunk.Piece.join b0
    (FunctionAlias.Chunk.Piece.join b1
    (FunctionAlias.Chunk.Piece.join b2
    (FunctionAlias.Chunk.Piece.join b3
    (FunctionAlias.Chunk.Piece.join b4
    (FunctionAlias.Chunk.Piece.join b5
    (FunctionAlias.Chunk.Piece.join b6
    (FunctionAlias.Chunk.Piece.endOfInput b7))))))))
theorem parsed : DateJSONSequence.parse tokens = some proposal.program := by kernel_rfl
theorem prefixOK : proposal.program.prologue.check = true := by kernel_rfl
theorem rows : proposal.program.statements =
    proposal.u0.1 ++ (proposal.u1.1 ++ (proposal.u2.1 ++ (proposal.u3.1 ++ (proposal.u4.1 ++ (proposal.u5.1 ++ (proposal.u6.1 ++ (proposal.u7.1 ++ (proposal.u8.1 ++ (proposal.u9.1 ++ (proposal.u10.1 ++ (proposal.u11.1))))))))))) := by kernel_rfl
theorem part0 : DateJSONSequence.run DateJSONSequence.output
    proposal.u0.1 = some proposal.u0.2 := by kernel_rfl
theorem part1 : DateJSONSequence.run proposal.u0.2
    proposal.u1.1 = some proposal.u1.2 := by kernel_rfl
theorem part2 : DateJSONSequence.run proposal.u1.2
    proposal.u2.1 = some proposal.u2.2 := by kernel_rfl
theorem part3 : DateJSONSequence.run proposal.u2.2
    proposal.u3.1 = some proposal.u3.2 := by kernel_rfl
theorem part4 : DateJSONSequence.run proposal.u3.2
    proposal.u4.1 = some proposal.u4.2 := by kernel_rfl
theorem part5 : DateJSONSequence.run proposal.u4.2
    proposal.u5.1 = some proposal.u5.2 := by kernel_rfl
theorem part6 : DateJSONSequence.run proposal.u5.2
    proposal.u6.1 = some proposal.u6.2 := by kernel_rfl
theorem part7 : DateJSONSequence.run proposal.u6.2
    proposal.u7.1 = some proposal.u7.2 := by kernel_rfl
theorem part8 : DateJSONSequence.run proposal.u7.2
    proposal.u8.1 = some proposal.u8.2 := by kernel_rfl
theorem part9 : DateJSONSequence.run proposal.u8.2
    proposal.u9.1 = some proposal.u9.2 := by kernel_rfl
theorem part10 : DateJSONSequence.run proposal.u9.2
    proposal.u10.1 = some proposal.u10.2 := by kernel_rfl
theorem part11 : DateJSONSequence.run proposal.u10.2
    proposal.u11.1 = some proposal.u11.2 := by kernel_rfl
theorem evaluated : DateJSONSequence.check proposal.program = true :=
  DateJSONSequence.combined prefixOK rows (DateJSONSequence.continued part0
    (DateJSONSequence.continued part1
    (DateJSONSequence.continued part2
    (DateJSONSequence.continued part3
    (DateJSONSequence.continued part4
    (DateJSONSequence.continued part5
    (DateJSONSequence.continued part6
    (DateJSONSequence.continued part7
    (DateJSONSequence.continued part8
    (DateJSONSequence.continued part9
    (DateJSONSequence.continued part10
    (part11))))))))))))
def literal := include_str "Case0.body"
theorem s3 : proposal.c6.before proposal.c7.text = proposal.s3 := by kernel_rfl
theorem s2 : proposal.c4.before (proposal.c5.before proposal.s3) = proposal.s2 := by kernel_rfl
theorem s1 : proposal.c2.before (proposal.c3.before proposal.s2) = proposal.s1 := by kernel_rfl
theorem s0 : proposal.c0.before (proposal.c1.before proposal.s1) = literal := by kernel_rfl
theorem source : raw = header ++ literal := by kernel_rfl
theorem bind : raw = header ++ body := by
  rw [body,s3,s2,s1,s0]
  exact source
theorem proved : ∀ strict, DateJSONSequence.Pass strict (script strict raw) :=
  DateJSONSequence.pass bind comment lex parsed evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
