namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def proposal : ArgumentIteratorFramesChunks := argumentIteratorFramesSnapshot% "Case0.body"
def body := proposal.c0.before (proposal.c1.before (proposal.c2.before (proposal.c3.before (proposal.c4.before (proposal.c5.before (proposal.c6.before (proposal.c7.text)))))))
def tokens := proposal.c0.tokens ++ (proposal.c1.tokens ++ (proposal.c2.tokens ++ (proposal.c3.tokens ++ (proposal.c4.tokens ++ (proposal.c5.tokens ++ (proposal.c6.tokens ++ (proposal.c7.tokens)))))))

theorem comment : headerOK header = true := by kernel_rfl
theorem b0 : proposal.c0.Verified ArgumentIteratorFrames.scheme false := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b1 : proposal.c1.Verified ArgumentIteratorFrames.scheme proposal.c0.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b2 : proposal.c2.Verified ArgumentIteratorFrames.scheme proposal.c1.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b3 : proposal.c3.Verified ArgumentIteratorFrames.scheme proposal.c2.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b4 : proposal.c4.Verified ArgumentIteratorFrames.scheme proposal.c3.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b5 : proposal.c5.Verified ArgumentIteratorFrames.scheme proposal.c4.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b6 : proposal.c6.Verified ArgumentIteratorFrames.scheme proposal.c5.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b7 : proposal.c7.Finished ArgumentIteratorFrames.scheme proposal.c6.next := by
  unfold SmScanner.Piece.Finished
  kernel_rfl
theorem pieces : SmScanner.lex ArgumentIteratorFrames.scheme body = .ok tokens :=
  SmScanner.lexical (SmScanner.Piece.join b0
    (SmScanner.Piece.join b1
    (SmScanner.Piece.join b2
    (SmScanner.Piece.join b3
    (SmScanner.Piece.join b4
    (SmScanner.Piece.join b5
    (SmScanner.Piece.join b6
    (SmScanner.Piece.endOfInput b7))))))))
theorem parsed : ArgumentIteratorFrames.parse tokens = some proposal.program := by kernel_rfl
theorem evaluated : ArgumentIteratorFrames.check proposal.program = true := argumentIteratorFramesChecked% "Case0.body"
def literal := include_str "Case0.body"
theorem s3 : proposal.c6.before proposal.c7.text = proposal.s3 := by kernel_rfl
theorem s2 : proposal.c4.before (proposal.c5.before proposal.s3) = proposal.s2 := by kernel_rfl
theorem s1 : proposal.c2.before (proposal.c3.before proposal.s2) = proposal.s1 := by kernel_rfl
theorem s0 : proposal.c0.before (proposal.c1.before proposal.s1) = literal := by kernel_rfl
theorem source : raw = header ++ literal := by kernel_rfl
theorem bind : raw = header ++ body := by
  rw [body,s3,s2,s1,s0]
  exact source
theorem plain0 : ArgumentIteratorFrames.plain proposal.c0.text = true := by kernel_rfl
theorem plain1 : ArgumentIteratorFrames.plain proposal.c1.text = true := by kernel_rfl
theorem plain2 : ArgumentIteratorFrames.plain proposal.c2.text = true := by kernel_rfl
theorem plain3 : ArgumentIteratorFrames.plain proposal.c3.text = true := by kernel_rfl
theorem plain4 : ArgumentIteratorFrames.plain proposal.c4.text = true := by kernel_rfl
theorem plain5 : ArgumentIteratorFrames.plain proposal.c5.text = true := by kernel_rfl
theorem plain6 : ArgumentIteratorFrames.plain proposal.c6.text = true := by kernel_rfl
theorem plain7 : ArgumentIteratorFrames.plain proposal.c7.text = true := by kernel_rfl
theorem spelling : ArgumentIteratorFrames.plain body = true :=
  ArgumentIteratorFrames.plain_before (a:=proposal.c0) plain0 (
    ArgumentIteratorFrames.plain_before (a:=proposal.c1) plain1 (
    ArgumentIteratorFrames.plain_before (a:=proposal.c2) plain2 (
    ArgumentIteratorFrames.plain_before (a:=proposal.c3) plain3 (
    ArgumentIteratorFrames.plain_before (a:=proposal.c4) plain4 (
    ArgumentIteratorFrames.plain_before (a:=proposal.c5) plain5 (
    ArgumentIteratorFrames.plain_before (a:=proposal.c6) plain6 (plain7)))))))
theorem lex : ArgumentIteratorFrames.lexAll body = .ok tokens :=
  ArgumentIteratorFrames.lexed spelling pieces
theorem proved : ArgumentIteratorFrames.Pass false (script false raw) :=
  ArgumentIteratorFrames.pass bind comment lex parsed evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
