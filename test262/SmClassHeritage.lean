namespace Case0


def header := include_str "Case0.header"
def proposal : SmClassHeritageChunks := smClassHeritageSnapshot% "Case0.body"
def body := proposal.c0.before (proposal.c1.before (proposal.c2.before (proposal.c3.before (proposal.c4.before (proposal.c5.before (proposal.c6.before (proposal.c7.before (proposal.c8.before (proposal.c9.before (proposal.c10.before (proposal.c11.before (proposal.c12.before (proposal.c13.before (proposal.c14.before (proposal.c15.before (proposal.c16.before (proposal.c17.text)))))))))))))))))
-- Replay and echo the exact same source spelling.
def raw := header ++ body
def tokens := proposal.c0.tokens ++ (proposal.c1.tokens ++ (proposal.c2.tokens ++ (proposal.c3.tokens ++ (proposal.c4.tokens ++ (proposal.c5.tokens ++ (proposal.c6.tokens ++ (proposal.c7.tokens ++ (proposal.c8.tokens ++ (proposal.c9.tokens ++ (proposal.c10.tokens ++ (proposal.c11.tokens ++ (proposal.c12.tokens ++ (proposal.c13.tokens ++ (proposal.c14.tokens ++ (proposal.c15.tokens ++ (proposal.c16.tokens ++ (proposal.c17.tokens)))))))))))))))))

theorem bind : raw = header ++ body := rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem b0 : proposal.c0.Verified SmClassHeritage.scheme false := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b1 : proposal.c1.Verified SmClassHeritage.scheme proposal.c0.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b2 : proposal.c2.Verified SmClassHeritage.scheme proposal.c1.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b3 : proposal.c3.Verified SmClassHeritage.scheme proposal.c2.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b4 : proposal.c4.Verified SmClassHeritage.scheme proposal.c3.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b5 : proposal.c5.Verified SmClassHeritage.scheme proposal.c4.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b6 : proposal.c6.Verified SmClassHeritage.scheme proposal.c5.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b7 : proposal.c7.Verified SmClassHeritage.scheme proposal.c6.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b8 : proposal.c8.Verified SmClassHeritage.scheme proposal.c7.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b9 : proposal.c9.Verified SmClassHeritage.scheme proposal.c8.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b10 : proposal.c10.Verified SmClassHeritage.scheme proposal.c9.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b11 : proposal.c11.Verified SmClassHeritage.scheme proposal.c10.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b12 : proposal.c12.Verified SmClassHeritage.scheme proposal.c11.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b13 : proposal.c13.Verified SmClassHeritage.scheme proposal.c12.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b14 : proposal.c14.Verified SmClassHeritage.scheme proposal.c13.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b15 : proposal.c15.Verified SmClassHeritage.scheme proposal.c14.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b16 : proposal.c16.Verified SmClassHeritage.scheme proposal.c15.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b17 : proposal.c17.Finished SmClassHeritage.scheme proposal.c16.next := by
  unfold SmScanner.Piece.Finished
  kernel_rfl
theorem lex : SmClassHeritage.lex body = .ok tokens :=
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
    (SmScanner.Piece.join b11
    (SmScanner.Piece.join b12
    (SmScanner.Piece.join b13
    (SmScanner.Piece.join b14
    (SmScanner.Piece.join b15
    (SmScanner.Piece.join b16
    (SmScanner.Piece.endOfInput b17))))))))))))))))))
theorem parse : SmClassHeritage.parse tokens = some proposal.program := by kernel_rfl
theorem evaluated : SmClassHeritage.approved proposal.program = true := by kernel_rfl
theorem proved : ∀ strict, SmClassHeritage.Pass strict (script strict raw) :=
  SmClassHeritage.verified bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
