namespace Case0


def header := include_str "Case0.header"
def proposal : SmTypedIncludesChunks := smTypedIncludesSnapshot% "Case0.body"
def body := proposal.c0.before (proposal.c1.before (proposal.c2.before (proposal.c3.before (proposal.c4.before (proposal.c5.before (proposal.c6.before (proposal.c7.before (proposal.c8.before (proposal.c9.before (proposal.c10.before (proposal.c11.text)))))))))))
-- Replay and echo the exact same source spelling.
def raw := header ++ body
def tokens := proposal.c0.tokens ++ (proposal.c1.tokens ++ (proposal.c2.tokens ++ (proposal.c3.tokens ++ (proposal.c4.tokens ++ (proposal.c5.tokens ++ (proposal.c6.tokens ++ (proposal.c7.tokens ++ (proposal.c8.tokens ++ (proposal.c9.tokens ++ (proposal.c10.tokens ++ (proposal.c11.tokens)))))))))))

theorem bind : raw = header ++ body := rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem b0 : proposal.c0.Verified SmTypedIncludes.scheme false := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b1 : proposal.c1.Verified SmTypedIncludes.scheme proposal.c0.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b2 : proposal.c2.Verified SmTypedIncludes.scheme proposal.c1.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b3 : proposal.c3.Verified SmTypedIncludes.scheme proposal.c2.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b4 : proposal.c4.Verified SmTypedIncludes.scheme proposal.c3.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b5 : proposal.c5.Verified SmTypedIncludes.scheme proposal.c4.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b6 : proposal.c6.Verified SmTypedIncludes.scheme proposal.c5.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b7 : proposal.c7.Verified SmTypedIncludes.scheme proposal.c6.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b8 : proposal.c8.Verified SmTypedIncludes.scheme proposal.c7.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b9 : proposal.c9.Verified SmTypedIncludes.scheme proposal.c8.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b10 : proposal.c10.Verified SmTypedIncludes.scheme proposal.c9.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b11 : proposal.c11.Finished SmTypedIncludes.scheme proposal.c10.next := by
  unfold SmScanner.Piece.Finished
  kernel_rfl
theorem lex : SmTypedIncludes.lex body = .ok tokens :=
  SmScanner.lexical (SmScanner.Piece.join b0
    (SmScanner.Piece.join b1
    (SmScanner.Piece.join b2
    (SmScanner.Piece.join b3
    (SmScanner.Piece.join b4
    (SmScanner.Piece.join b5
    (SmScanner.Piece.join b6
    (SmScanner.Piece.join b7
    (SmScanner.Piece.join b8
    (SmScanner.Piece.join b9
    (SmScanner.Piece.join b10
    (SmScanner.Piece.endOfInput b11))))))))))))
theorem parse : SmTypedIncludes.parse tokens = some proposal.program := by kernel_rfl
theorem included0 : SmTypedIncludes.setup proposal.program = true := by kernel_rfl
theorem included1 : SmTypedIncludes.pairAt proposal.program 0 = true := by kernel_rfl
theorem included2 : SmTypedIncludes.pairAt proposal.program 1 = true := by kernel_rfl
theorem included3 : SmTypedIncludes.pairAt proposal.program 2 = true := by kernel_rfl
theorem included4 : SmTypedIncludes.pairAt proposal.program 3 = true := by kernel_rfl
theorem included5 : SmTypedIncludes.pairAt proposal.program 4 = true := by kernel_rfl
theorem included6 : SmTypedIncludes.pairs 5 proposal.program.calls = [] := by kernel_rfl
theorem included7 : SmTypedIncludes.checkQuery proposal.program.input proposal.program.across = true := by kernel_rfl
theorem included8 : SmTypedIncludes.checkQuery proposal.program.input proposal.program.last = true := by kernel_rfl
theorem evaluated : SmTypedIncludes.approved proposal.program = true :=
  SmTypedIncludes.assembled included0 included1 included2 included3 included4 included5 included6 included7 included8
theorem proved : ∀ strict, SmTypedIncludes.Pass strict (script strict raw) :=
  SmTypedIncludes.verified bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
