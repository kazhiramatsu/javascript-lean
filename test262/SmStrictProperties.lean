namespace Case0


def header := include_str "Case0.header"
def proposal : SmStrictPropertiesChunks := smStrictPropertiesSnapshot% "Case0.body"
def body := proposal.c0.before (proposal.c1.before (proposal.c2.before (proposal.c3.before (proposal.c4.before (proposal.c5.before (proposal.c6.before (proposal.c7.before (proposal.c8.before (proposal.c9.before (proposal.c10.before (proposal.c11.before (proposal.c12.before (proposal.c13.before (proposal.c14.before (proposal.c15.before (proposal.c16.before (proposal.c17.before (proposal.c18.before (proposal.c19.before (proposal.c20.before (proposal.c21.before (proposal.c22.before (proposal.c23.before (proposal.c24.before (proposal.c25.before (proposal.c26.before (proposal.c27.before (proposal.c28.before (proposal.c29.before (proposal.c30.before (proposal.c31.text)))))))))))))))))))))))))))))))
-- Replay and echo the exact same source spelling.
def raw := header ++ body
def tokens := proposal.c0.tokens ++ (proposal.c1.tokens ++ (proposal.c2.tokens ++ (proposal.c3.tokens ++ (proposal.c4.tokens ++ (proposal.c5.tokens ++ (proposal.c6.tokens ++ (proposal.c7.tokens ++ (proposal.c8.tokens ++ (proposal.c9.tokens ++ (proposal.c10.tokens ++ (proposal.c11.tokens ++ (proposal.c12.tokens ++ (proposal.c13.tokens ++ (proposal.c14.tokens ++ (proposal.c15.tokens ++ (proposal.c16.tokens ++ (proposal.c17.tokens ++ (proposal.c18.tokens ++ (proposal.c19.tokens ++ (proposal.c20.tokens ++ (proposal.c21.tokens ++ (proposal.c22.tokens ++ (proposal.c23.tokens ++ (proposal.c24.tokens ++ (proposal.c25.tokens ++ (proposal.c26.tokens ++ (proposal.c27.tokens ++ (proposal.c28.tokens ++ (proposal.c29.tokens ++ (proposal.c30.tokens ++ (proposal.c31.tokens)))))))))))))))))))))))))))))))

theorem bind : raw = header ++ body := rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem b0 : proposal.c0.Verified SmStrictProperties.scheme false := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b1 : proposal.c1.Verified SmStrictProperties.scheme proposal.c0.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b2 : proposal.c2.Verified SmStrictProperties.scheme proposal.c1.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b3 : proposal.c3.Verified SmStrictProperties.scheme proposal.c2.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b4 : proposal.c4.Verified SmStrictProperties.scheme proposal.c3.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b5 : proposal.c5.Verified SmStrictProperties.scheme proposal.c4.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b6 : proposal.c6.Verified SmStrictProperties.scheme proposal.c5.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b7 : proposal.c7.Verified SmStrictProperties.scheme proposal.c6.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b8 : proposal.c8.Verified SmStrictProperties.scheme proposal.c7.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b9 : proposal.c9.Verified SmStrictProperties.scheme proposal.c8.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b10 : proposal.c10.Verified SmStrictProperties.scheme proposal.c9.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b11 : proposal.c11.Verified SmStrictProperties.scheme proposal.c10.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b12 : proposal.c12.Verified SmStrictProperties.scheme proposal.c11.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b13 : proposal.c13.Verified SmStrictProperties.scheme proposal.c12.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b14 : proposal.c14.Verified SmStrictProperties.scheme proposal.c13.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b15 : proposal.c15.Verified SmStrictProperties.scheme proposal.c14.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b16 : proposal.c16.Verified SmStrictProperties.scheme proposal.c15.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b17 : proposal.c17.Verified SmStrictProperties.scheme proposal.c16.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b18 : proposal.c18.Verified SmStrictProperties.scheme proposal.c17.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b19 : proposal.c19.Verified SmStrictProperties.scheme proposal.c18.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b20 : proposal.c20.Verified SmStrictProperties.scheme proposal.c19.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b21 : proposal.c21.Verified SmStrictProperties.scheme proposal.c20.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b22 : proposal.c22.Verified SmStrictProperties.scheme proposal.c21.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b23 : proposal.c23.Verified SmStrictProperties.scheme proposal.c22.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b24 : proposal.c24.Verified SmStrictProperties.scheme proposal.c23.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b25 : proposal.c25.Verified SmStrictProperties.scheme proposal.c24.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b26 : proposal.c26.Verified SmStrictProperties.scheme proposal.c25.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b27 : proposal.c27.Verified SmStrictProperties.scheme proposal.c26.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b28 : proposal.c28.Verified SmStrictProperties.scheme proposal.c27.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b29 : proposal.c29.Verified SmStrictProperties.scheme proposal.c28.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b30 : proposal.c30.Verified SmStrictProperties.scheme proposal.c29.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b31 : proposal.c31.Finished SmStrictProperties.scheme proposal.c30.next := by
  unfold SmScanner.Piece.Finished
  kernel_rfl
theorem lex : SmStrictProperties.lex body = .ok tokens :=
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
    (SmScanner.Piece.join b17
    (SmScanner.Piece.join b18
    (SmScanner.Piece.join b19
    (SmScanner.Piece.join b20
    (SmScanner.Piece.join b21
    (SmScanner.Piece.join b22
    (SmScanner.Piece.join b23
    (SmScanner.Piece.join b24
    (SmScanner.Piece.join b25
    (SmScanner.Piece.join b26
    (SmScanner.Piece.join b27
    (SmScanner.Piece.join b28
    (SmScanner.Piece.join b29
    (SmScanner.Piece.join b30
    (SmScanner.Piece.endOfInput b31))))))))))))))))))))))))))))))))
theorem parse : SmStrictProperties.parse tokens = some proposal.program := by kernel_rfl
theorem evaluated : SmStrictProperties.approved proposal.program = true := by kernel_rfl
theorem proved : ∀ strict, SmStrictProperties.Pass strict (script strict raw) :=
  SmStrictProperties.verified bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
