namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def proposal : DateAppearanceChunks := dateAppearanceSnapshot% "Case0.body"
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
theorem bindings : DateAppearance.Cuts.finish tokens proposal.program.rows =
    some proposal.program := by kernel_rfl

theorem row0 : DateAppearance.Cuts.Cut tokens proposal.program proposal.marks 0 := by
  unfold DateAppearance.Cuts.Cut
  kernel_rfl
theorem row1 : DateAppearance.Cuts.Cut tokens proposal.program proposal.marks 1 := by
  unfold DateAppearance.Cuts.Cut
  kernel_rfl
theorem row2 : DateAppearance.Cuts.Cut tokens proposal.program proposal.marks 2 := by
  unfold DateAppearance.Cuts.Cut
  kernel_rfl
theorem row3 : DateAppearance.Cuts.Cut tokens proposal.program proposal.marks 3 := by
  unfold DateAppearance.Cuts.Cut
  kernel_rfl
theorem row4 : DateAppearance.Cuts.Cut tokens proposal.program proposal.marks 4 := by
  unfold DateAppearance.Cuts.Cut
  kernel_rfl
theorem row5 : DateAppearance.Cuts.Cut tokens proposal.program proposal.marks 5 := by
  unfold DateAppearance.Cuts.Cut
  kernel_rfl
theorem row6 : DateAppearance.Cuts.Cut tokens proposal.program proposal.marks 6 := by
  unfold DateAppearance.Cuts.Cut
  kernel_rfl
theorem row7 : DateAppearance.Cuts.Cut tokens proposal.program proposal.marks 7 := by
  unfold DateAppearance.Cuts.Cut
  kernel_rfl
theorem row8 : DateAppearance.Cuts.Cut tokens proposal.program proposal.marks 8 := by
  unfold DateAppearance.Cuts.Cut
  kernel_rfl
theorem row9 : DateAppearance.Cuts.Cut tokens proposal.program proposal.marks 9 := by
  unfold DateAppearance.Cuts.Cut
  kernel_rfl
theorem row10 : DateAppearance.Cuts.Cut tokens proposal.program proposal.marks 10 := by
  unfold DateAppearance.Cuts.Cut
  kernel_rfl
theorem row11 : DateAppearance.Cuts.Cut tokens proposal.program proposal.marks 11 := by
  unfold DateAppearance.Cuts.Cut
  kernel_rfl
theorem row12 : DateAppearance.Cuts.Cut tokens proposal.program proposal.marks 12 := by
  unfold DateAppearance.Cuts.Cut
  kernel_rfl
theorem row13 : DateAppearance.Cuts.Cut tokens proposal.program proposal.marks 13 := by
  unfold DateAppearance.Cuts.Cut
  kernel_rfl
theorem row14 : DateAppearance.Cuts.Cut tokens proposal.program proposal.marks 14 := by
  unfold DateAppearance.Cuts.Cut
  kernel_rfl
theorem row15 : DateAppearance.Cuts.Cut tokens proposal.program proposal.marks 15 := by
  unfold DateAppearance.Cuts.Cut
  kernel_rfl

theorem consumed : DateAppearance.Cuts.Seen tokens proposal.program proposal.marks 16 0 := by
  unfold DateAppearance.Cuts.Seen
  kernel_rfl
theorem parse : DateAppearance.parse tokens = some proposal.program :=
  DateAppearance.Cuts.assembled proposal.marks bindings
    row0 row1 row2 row3 row4 row5 row6 row7
    row8 row9 row10 row11 row12 row13 row14 row15 consumed
theorem evaluated : DateAppearance.check proposal.program = true := by kernel_rfl
theorem proved : ∀ strict, DateAppearance.Pass strict (script strict raw) :=
  DateAppearance.pass bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
