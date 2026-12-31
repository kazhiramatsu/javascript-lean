namespace Case0


def header := include_str "Case0.header"
def proposal : SmTypedFindChunks := smTypedFindSnapshot% "Case0.body"
def body := proposal.c0.before (proposal.c1.before (proposal.c2.before (proposal.c3.before (proposal.c4.before (proposal.c5.before (proposal.c6.before (proposal.c7.before (proposal.c8.before (proposal.c9.before (proposal.c10.before (proposal.c11.text)))))))))))
-- Replay and echo the exact same source spelling.
def raw := header ++ body
def tokens := proposal.c0.tokens ++ (proposal.c1.tokens ++ (proposal.c2.tokens ++ (proposal.c3.tokens ++ (proposal.c4.tokens ++ (proposal.c5.tokens ++ (proposal.c6.tokens ++ (proposal.c7.tokens ++ (proposal.c8.tokens ++ (proposal.c9.tokens ++ (proposal.c10.tokens ++ (proposal.c11.tokens)))))))))))

theorem bind : raw = header ++ body := rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem b0 : proposal.c0.Verified SmTypedFind.scheme false := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b1 : proposal.c1.Verified SmTypedFind.scheme proposal.c0.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b2 : proposal.c2.Verified SmTypedFind.scheme proposal.c1.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b3 : proposal.c3.Verified SmTypedFind.scheme proposal.c2.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b4 : proposal.c4.Verified SmTypedFind.scheme proposal.c3.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b5 : proposal.c5.Verified SmTypedFind.scheme proposal.c4.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b6 : proposal.c6.Verified SmTypedFind.scheme proposal.c5.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b7 : proposal.c7.Verified SmTypedFind.scheme proposal.c6.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b8 : proposal.c8.Verified SmTypedFind.scheme proposal.c7.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b9 : proposal.c9.Verified SmTypedFind.scheme proposal.c8.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b10 : proposal.c10.Verified SmTypedFind.scheme proposal.c9.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b11 : proposal.c11.Finished SmTypedFind.scheme proposal.c10.next := by
  unfold SmScanner.Piece.Finished
  kernel_rfl
theorem lex : SmTypedFind.lex body = .ok tokens :=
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
theorem parse : SmTypedFind.parse tokens = some proposal.program := by kernel_rfl
theorem checked0 : SmTypedFind.capacity proposal.program = true := by kernel_rfl
theorem checked1 : SmTypedFind.firstInput proposal.program = true := by kernel_rfl
theorem checked2 : SmTypedFind.checkPair proposal.program false = true := by kernel_rfl
theorem checked3 : SmTypedFind.checkPair proposal.program true = true := by kernel_rfl
theorem checked4 : SmTypedFind.floatsAt proposal.program .float32 = true := by kernel_rfl
theorem checked5 : SmTypedFind.floatsAt proposal.program .float64 = true := by kernel_rfl
theorem checked6 : SmTypedFind.floatsAt proposal.program .float16 = true := by kernel_rfl
theorem checked7 : SmTypedFind.outcomes proposal.program = true := by kernel_rfl
theorem evaluated : SmTypedFind.approved proposal.program = true :=
  SmTypedFind.assembled checked0 checked1 checked2 checked3 checked4 checked5 checked6 checked7
theorem proved : ∀ strict, SmTypedFind.Pass strict (script strict raw) :=
  SmTypedFind.verified bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
