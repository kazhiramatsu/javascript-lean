namespace Case0


def header := include_str "Case0.header"
def proposal : SmTypedLocateChunks := smTypedLocateSnapshot% "Case0.body"
def body := proposal.c0.before (proposal.c1.before (proposal.c2.before (proposal.c3.before (proposal.c4.before (proposal.c5.before (proposal.c6.before (proposal.c7.before (proposal.c8.before (proposal.c9.before (proposal.c10.before (proposal.c11.before (proposal.c12.before (proposal.c13.before (proposal.c14.before (proposal.c15.before (proposal.c16.before (proposal.c17.before (proposal.c18.before (proposal.c19.before (proposal.c20.before (proposal.c21.before (proposal.c22.before (proposal.c23.before (proposal.c24.before (proposal.c25.before (proposal.c26.before (proposal.c27.before (proposal.c28.before (proposal.c29.before (proposal.c30.before (proposal.c31.text)))))))))))))))))))))))))))))))
-- Replay and echo the exact same source spelling.
def raw := header ++ body
def tokens := proposal.c0.tokens ++ (proposal.c1.tokens ++ (proposal.c2.tokens ++ (proposal.c3.tokens ++ (proposal.c4.tokens ++ (proposal.c5.tokens ++ (proposal.c6.tokens ++ (proposal.c7.tokens ++ (proposal.c8.tokens ++ (proposal.c9.tokens ++ (proposal.c10.tokens ++ (proposal.c11.tokens ++ (proposal.c12.tokens ++ (proposal.c13.tokens ++ (proposal.c14.tokens ++ (proposal.c15.tokens ++ (proposal.c16.tokens ++ (proposal.c17.tokens ++ (proposal.c18.tokens ++ (proposal.c19.tokens ++ (proposal.c20.tokens ++ (proposal.c21.tokens ++ (proposal.c22.tokens ++ (proposal.c23.tokens ++ (proposal.c24.tokens ++ (proposal.c25.tokens ++ (proposal.c26.tokens ++ (proposal.c27.tokens ++ (proposal.c28.tokens ++ (proposal.c29.tokens ++ (proposal.c30.tokens ++ (proposal.c31.tokens)))))))))))))))))))))))))))))))

theorem bind : raw = header ++ body := rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem b0 : proposal.c0.Verified SmTypedLocate.scheme false := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b1 : proposal.c1.Verified SmTypedLocate.scheme proposal.c0.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b2 : proposal.c2.Verified SmTypedLocate.scheme proposal.c1.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b3 : proposal.c3.Verified SmTypedLocate.scheme proposal.c2.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b4 : proposal.c4.Verified SmTypedLocate.scheme proposal.c3.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b5 : proposal.c5.Verified SmTypedLocate.scheme proposal.c4.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b6 : proposal.c6.Verified SmTypedLocate.scheme proposal.c5.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b7 : proposal.c7.Verified SmTypedLocate.scheme proposal.c6.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b8 : proposal.c8.Verified SmTypedLocate.scheme proposal.c7.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b9 : proposal.c9.Verified SmTypedLocate.scheme proposal.c8.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b10 : proposal.c10.Verified SmTypedLocate.scheme proposal.c9.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b11 : proposal.c11.Verified SmTypedLocate.scheme proposal.c10.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b12 : proposal.c12.Verified SmTypedLocate.scheme proposal.c11.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b13 : proposal.c13.Verified SmTypedLocate.scheme proposal.c12.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b14 : proposal.c14.Verified SmTypedLocate.scheme proposal.c13.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b15 : proposal.c15.Verified SmTypedLocate.scheme proposal.c14.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b16 : proposal.c16.Verified SmTypedLocate.scheme proposal.c15.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b17 : proposal.c17.Verified SmTypedLocate.scheme proposal.c16.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b18 : proposal.c18.Verified SmTypedLocate.scheme proposal.c17.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b19 : proposal.c19.Verified SmTypedLocate.scheme proposal.c18.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b20 : proposal.c20.Verified SmTypedLocate.scheme proposal.c19.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b21 : proposal.c21.Verified SmTypedLocate.scheme proposal.c20.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b22 : proposal.c22.Verified SmTypedLocate.scheme proposal.c21.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b23 : proposal.c23.Verified SmTypedLocate.scheme proposal.c22.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b24 : proposal.c24.Verified SmTypedLocate.scheme proposal.c23.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b25 : proposal.c25.Verified SmTypedLocate.scheme proposal.c24.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b26 : proposal.c26.Verified SmTypedLocate.scheme proposal.c25.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b27 : proposal.c27.Verified SmTypedLocate.scheme proposal.c26.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b28 : proposal.c28.Verified SmTypedLocate.scheme proposal.c27.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b29 : proposal.c29.Verified SmTypedLocate.scheme proposal.c28.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b30 : proposal.c30.Verified SmTypedLocate.scheme proposal.c29.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b31 : proposal.c31.Finished SmTypedLocate.scheme proposal.c30.next := by
  unfold SmScanner.Piece.Finished
  kernel_rfl
theorem lex : SmTypedLocate.lex body = .ok tokens :=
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
theorem parse : SmTypedLocate.parse tokens = some proposal.program := by kernel_rfl
theorem frontValid : SmTypedLocate.metadata false proposal.program.front = true := by kernel_rfl
theorem front0 : SmTypedLocate.checkAt false proposal.program.front 0 = true := by kernel_rfl
theorem front1 : SmTypedLocate.checkAt false proposal.program.front 1 = true := by kernel_rfl
theorem front2 : SmTypedLocate.checkAt false proposal.program.front 2 = true := by kernel_rfl
theorem front3 : SmTypedLocate.checkAt false proposal.program.front 3 = true := by kernel_rfl
theorem front4 : SmTypedLocate.checkAt false proposal.program.front 4 = true := by kernel_rfl
theorem front5 : SmTypedLocate.checkAt false proposal.program.front 5 = true := by kernel_rfl
theorem front6 : SmTypedLocate.checkAt false proposal.program.front 6 = true := by kernel_rfl
theorem front7 : SmTypedLocate.checkAt false proposal.program.front 7 = true := by kernel_rfl
theorem front8 : SmTypedLocate.checkAt false proposal.program.front 8 = true := by kernel_rfl
theorem front9 : SmTypedLocate.checkAt false proposal.program.front 9 = true := by kernel_rfl
theorem front10 : SmTypedLocate.checkAt false proposal.program.front 10 = true := by kernel_rfl
theorem front11 : SmTypedLocate.checkAt false proposal.program.front 11 = true := by kernel_rfl
theorem front12 : SmTypedLocate.checkAt false proposal.program.front 12 = true := by kernel_rfl
theorem front13 : SmTypedLocate.checkAt false proposal.program.front 13 = true := by kernel_rfl
theorem front14 : SmTypedLocate.checkAt false proposal.program.front 14 = true := by kernel_rfl
theorem front15 : SmTypedLocate.checkAt false proposal.program.front 15 = true := by kernel_rfl
theorem front16 : SmTypedLocate.checkAt false proposal.program.front 16 = true := by kernel_rfl
theorem front17 : SmTypedLocate.checkAt false proposal.program.front 17 = true := by kernel_rfl
theorem front18 : SmTypedLocate.checkAt false proposal.program.front 18 = true := by kernel_rfl
theorem front19 : SmTypedLocate.checkAt false proposal.program.front 19 = true := by kernel_rfl
theorem front20 : SmTypedLocate.checkAt false proposal.program.front 20 = true := by kernel_rfl
theorem front21 : SmTypedLocate.checkAt false proposal.program.front 21 = true := by kernel_rfl
theorem front22 : SmTypedLocate.checkAt false proposal.program.front 22 = true := by kernel_rfl
theorem frontRest : SmTypedLocate.allAt false proposal.program.front 23 = true := by kernel_rfl
theorem frontProved : SmTypedLocate.valid false proposal.program.front = true :=
  SmTypedLocate.assemble frontValid (SmTypedLocate.prior front0
    (SmTypedLocate.prior front1
    (SmTypedLocate.prior front2
    (SmTypedLocate.prior front3
    (SmTypedLocate.prior front4
    (SmTypedLocate.prior front5
    (SmTypedLocate.prior front6
    (SmTypedLocate.prior front7
    (SmTypedLocate.prior front8
    (SmTypedLocate.prior front9
    (SmTypedLocate.prior front10
    (SmTypedLocate.prior front11
    (SmTypedLocate.prior front12
    (SmTypedLocate.prior front13
    (SmTypedLocate.prior front14
    (SmTypedLocate.prior front15
    (SmTypedLocate.prior front16
    (SmTypedLocate.prior front17
    (SmTypedLocate.prior front18
    (SmTypedLocate.prior front19
    (SmTypedLocate.prior front20
    (SmTypedLocate.prior front21
    (SmTypedLocate.prior front22
    (frontRest))))))))))))))))))))))))
theorem backValid : SmTypedLocate.metadata true proposal.program.back = true := by kernel_rfl
theorem back0 : SmTypedLocate.checkAt true proposal.program.back 0 = true := by kernel_rfl
theorem back1 : SmTypedLocate.checkAt true proposal.program.back 1 = true := by kernel_rfl
theorem back2 : SmTypedLocate.checkAt true proposal.program.back 2 = true := by kernel_rfl
theorem back3 : SmTypedLocate.checkAt true proposal.program.back 3 = true := by kernel_rfl
theorem back4 : SmTypedLocate.checkAt true proposal.program.back 4 = true := by kernel_rfl
theorem back5 : SmTypedLocate.checkAt true proposal.program.back 5 = true := by kernel_rfl
theorem back6 : SmTypedLocate.checkAt true proposal.program.back 6 = true := by kernel_rfl
theorem back7 : SmTypedLocate.checkAt true proposal.program.back 7 = true := by kernel_rfl
theorem back8 : SmTypedLocate.checkAt true proposal.program.back 8 = true := by kernel_rfl
theorem back9 : SmTypedLocate.checkAt true proposal.program.back 9 = true := by kernel_rfl
theorem back10 : SmTypedLocate.checkAt true proposal.program.back 10 = true := by kernel_rfl
theorem back11 : SmTypedLocate.checkAt true proposal.program.back 11 = true := by kernel_rfl
theorem back12 : SmTypedLocate.checkAt true proposal.program.back 12 = true := by kernel_rfl
theorem back13 : SmTypedLocate.checkAt true proposal.program.back 13 = true := by kernel_rfl
theorem back14 : SmTypedLocate.checkAt true proposal.program.back 14 = true := by kernel_rfl
theorem back15 : SmTypedLocate.checkAt true proposal.program.back 15 = true := by kernel_rfl
theorem back16 : SmTypedLocate.checkAt true proposal.program.back 16 = true := by kernel_rfl
theorem back17 : SmTypedLocate.checkAt true proposal.program.back 17 = true := by kernel_rfl
theorem back18 : SmTypedLocate.checkAt true proposal.program.back 18 = true := by kernel_rfl
theorem back19 : SmTypedLocate.checkAt true proposal.program.back 19 = true := by kernel_rfl
theorem back20 : SmTypedLocate.checkAt true proposal.program.back 20 = true := by kernel_rfl
theorem back21 : SmTypedLocate.checkAt true proposal.program.back 21 = true := by kernel_rfl
theorem back22 : SmTypedLocate.checkAt true proposal.program.back 22 = true := by kernel_rfl
theorem back23 : SmTypedLocate.checkAt true proposal.program.back 23 = true := by kernel_rfl
theorem back24 : SmTypedLocate.checkAt true proposal.program.back 24 = true := by kernel_rfl
theorem backRest : SmTypedLocate.allAt true proposal.program.back 25 = true := by kernel_rfl
theorem backProved : SmTypedLocate.valid true proposal.program.back = true :=
  SmTypedLocate.assemble backValid (SmTypedLocate.prior back0
    (SmTypedLocate.prior back1
    (SmTypedLocate.prior back2
    (SmTypedLocate.prior back3
    (SmTypedLocate.prior back4
    (SmTypedLocate.prior back5
    (SmTypedLocate.prior back6
    (SmTypedLocate.prior back7
    (SmTypedLocate.prior back8
    (SmTypedLocate.prior back9
    (SmTypedLocate.prior back10
    (SmTypedLocate.prior back11
    (SmTypedLocate.prior back12
    (SmTypedLocate.prior back13
    (SmTypedLocate.prior back14
    (SmTypedLocate.prior back15
    (SmTypedLocate.prior back16
    (SmTypedLocate.prior back17
    (SmTypedLocate.prior back18
    (SmTypedLocate.prior back19
    (SmTypedLocate.prior back20
    (SmTypedLocate.prior back21
    (SmTypedLocate.prior back22
    (SmTypedLocate.prior back23
    (SmTypedLocate.prior back24
    (backRest))))))))))))))))))))))))))
theorem evaluated : SmTypedLocate.approved proposal.program = true := SmTypedLocate.both frontProved backProved
theorem proved : ∀ strict, SmTypedLocate.Pass strict (script strict raw) :=
  SmTypedLocate.verified bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
