namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def proposal : FunctionNameAssignmentChunks := functionNameAssignmentSnapshot% "Case0.body"
def body := proposal.c0.before (proposal.c1.before (proposal.c2.before (proposal.c3.before (proposal.c4.before (proposal.c5.before (proposal.c6.before (proposal.c7.text)))))))
def tokens := proposal.c0.tokens ++ (proposal.c1.tokens ++ (proposal.c2.tokens ++ (proposal.c3.tokens ++ (proposal.c4.tokens ++ (proposal.c5.tokens ++ (proposal.c6.tokens ++ (proposal.c7.tokens)))))))

theorem comment : headerOK header = true := by kernel_rfl
theorem b0 : proposal.c0.Verified FunctionNameAssignment.scheme false := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b1 : proposal.c1.Verified FunctionNameAssignment.scheme proposal.c0.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b2 : proposal.c2.Verified FunctionNameAssignment.scheme proposal.c1.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b3 : proposal.c3.Verified FunctionNameAssignment.scheme proposal.c2.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b4 : proposal.c4.Verified FunctionNameAssignment.scheme proposal.c3.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b5 : proposal.c5.Verified FunctionNameAssignment.scheme proposal.c4.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b6 : proposal.c6.Verified FunctionNameAssignment.scheme proposal.c5.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b7 : proposal.c7.Finished FunctionNameAssignment.scheme proposal.c6.next := by
  unfold SmScanner.Piece.Finished
  kernel_rfl
theorem pieces : SmScanner.lex FunctionNameAssignment.scheme body = .ok tokens :=
  SmScanner.lexical (SmScanner.Piece.join b0
    (SmScanner.Piece.join b1
    (SmScanner.Piece.join b2
    (SmScanner.Piece.join b3
    (SmScanner.Piece.join b4
    (SmScanner.Piece.join b5
    (SmScanner.Piece.join b6
    (SmScanner.Piece.endOfInput b7))))))))
theorem parsed : FunctionNameAssignment.parse tokens = some proposal.program := by
  apply FunctionNameAssignment.assembled (s:=proposal.layout)
  case a0 =>
    apply FunctionNameAssignment.staged (q:=proposal.chain)
    all_goals kernel_rfl
  all_goals kernel_rfl
theorem evaluated : FunctionNameAssignment.check proposal.program = true := by kernel_rfl
def literal := include_str "Case0.body"
theorem s3 : proposal.c6.before proposal.c7.text = proposal.s3 := by kernel_rfl
theorem s2 : proposal.c4.before (proposal.c5.before proposal.s3) = proposal.s2 := by kernel_rfl
theorem s1 : proposal.c2.before (proposal.c3.before proposal.s2) = proposal.s1 := by kernel_rfl
theorem s4 : proposal.c1.before proposal.s1 = proposal.s4 := by kernel_rfl
theorem s0 : proposal.c0.before proposal.s4 = literal := by kernel_rfl
theorem source : raw = header ++ literal := by kernel_rfl
theorem bind : raw = header ++ body := by
  rw [body,s3,s2,s1,s4,s0]
  exact source
theorem plain0 : FunctionNameAssignment.plain proposal.c0.text = true := by kernel_rfl
theorem plain1 : FunctionNameAssignment.plain proposal.c1.text = true := by kernel_rfl
theorem plain2 : FunctionNameAssignment.plain proposal.c2.text = true := by kernel_rfl
theorem plain3 : FunctionNameAssignment.plain proposal.c3.text = true := by kernel_rfl
theorem plain4 : FunctionNameAssignment.plain proposal.c4.text = true := by kernel_rfl
theorem plain5 : FunctionNameAssignment.plain proposal.c5.text = true := by kernel_rfl
theorem plain6 : FunctionNameAssignment.plain proposal.c6.text = true := by kernel_rfl
theorem plain7 : FunctionNameAssignment.plain proposal.c7.text = true := by kernel_rfl
theorem spelling : FunctionNameAssignment.plain body = true :=
  FunctionNameAssignment.plain_before (a:=proposal.c0) plain0 (
    FunctionNameAssignment.plain_before (a:=proposal.c1) plain1 (
    FunctionNameAssignment.plain_before (a:=proposal.c2) plain2 (
    FunctionNameAssignment.plain_before (a:=proposal.c3) plain3 (
    FunctionNameAssignment.plain_before (a:=proposal.c4) plain4 (
    FunctionNameAssignment.plain_before (a:=proposal.c5) plain5 (
    FunctionNameAssignment.plain_before (a:=proposal.c6) plain6 (plain7)))))))
theorem lex : FunctionNameAssignment.lexAll body = .ok tokens :=
  FunctionNameAssignment.lexed spelling pieces
theorem proved : FunctionNameAssignment.Pass false (script false raw) :=
  FunctionNameAssignment.pass bind comment lex parsed evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
