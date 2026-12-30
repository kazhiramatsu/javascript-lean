namespace Case0


def header := include_str "Case0.header"
def proposal : SmClassLabelsChunks := smClassLabelsSnapshot% "Case0.body"
def body := proposal.c0.before (proposal.c1.before (proposal.c2.before (proposal.c3.before (proposal.c4.before (proposal.c5.before (proposal.c6.before (proposal.c7.before (proposal.c8.before (proposal.c9.before (proposal.c10.before (proposal.c11.before (proposal.c12.before (proposal.c13.before (proposal.c14.before (proposal.c15.before (proposal.c16.before (proposal.c17.before (proposal.c18.before (proposal.c19.before (proposal.c20.before (proposal.c21.before (proposal.c22.before (proposal.c23.before (proposal.c24.before (proposal.c25.before (proposal.c26.before (proposal.c27.before (proposal.c28.before (proposal.c29.before (proposal.c30.before (proposal.c31.before (proposal.c32.before (proposal.c33.before (proposal.c34.before (proposal.c35.before (proposal.c36.before (proposal.c37.before (proposal.c38.before (proposal.c39.before (proposal.c40.before (proposal.c41.before (proposal.c42.before (proposal.c43.before (proposal.c44.before (proposal.c45.before (proposal.c46.before (proposal.c47.before (proposal.c48.before (proposal.c49.before (proposal.c50.before (proposal.c51.before (proposal.c52.before (proposal.c53.before (proposal.c54.before (proposal.c55.text)))))))))))))))))))))))))))))))))))))))))))))))))))))))
-- Replay and echo the exact same source spelling.
def raw := header ++ body
def tokens := proposal.c0.tokens ++ (proposal.c1.tokens ++ (proposal.c2.tokens ++ (proposal.c3.tokens ++ (proposal.c4.tokens ++ (proposal.c5.tokens ++ (proposal.c6.tokens ++ (proposal.c7.tokens ++ (proposal.c8.tokens ++ (proposal.c9.tokens ++ (proposal.c10.tokens ++ (proposal.c11.tokens ++ (proposal.c12.tokens ++ (proposal.c13.tokens ++ (proposal.c14.tokens ++ (proposal.c15.tokens ++ (proposal.c16.tokens ++ (proposal.c17.tokens ++ (proposal.c18.tokens ++ (proposal.c19.tokens ++ (proposal.c20.tokens ++ (proposal.c21.tokens ++ (proposal.c22.tokens ++ (proposal.c23.tokens ++ (proposal.c24.tokens ++ (proposal.c25.tokens ++ (proposal.c26.tokens ++ (proposal.c27.tokens ++ (proposal.c28.tokens ++ (proposal.c29.tokens ++ (proposal.c30.tokens ++ (proposal.c31.tokens ++ (proposal.c32.tokens ++ (proposal.c33.tokens ++ (proposal.c34.tokens ++ (proposal.c35.tokens ++ (proposal.c36.tokens ++ (proposal.c37.tokens ++ (proposal.c38.tokens ++ (proposal.c39.tokens ++ (proposal.c40.tokens ++ (proposal.c41.tokens ++ (proposal.c42.tokens ++ (proposal.c43.tokens ++ (proposal.c44.tokens ++ (proposal.c45.tokens ++ (proposal.c46.tokens ++ (proposal.c47.tokens ++ (proposal.c48.tokens ++ (proposal.c49.tokens ++ (proposal.c50.tokens ++ (proposal.c51.tokens ++ (proposal.c52.tokens ++ (proposal.c53.tokens ++ (proposal.c54.tokens ++ (proposal.c55.tokens)))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem bind : raw = header ++ body := rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem b0 : proposal.c0.Verified SmClassLabels.scheme false := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b1 : proposal.c1.Verified SmClassLabels.scheme proposal.c0.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b2 : proposal.c2.Verified SmClassLabels.scheme proposal.c1.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b3 : proposal.c3.Verified SmClassLabels.scheme proposal.c2.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b4 : proposal.c4.Verified SmClassLabels.scheme proposal.c3.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b5 : proposal.c5.Verified SmClassLabels.scheme proposal.c4.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b6 : proposal.c6.Verified SmClassLabels.scheme proposal.c5.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b7 : proposal.c7.Verified SmClassLabels.scheme proposal.c6.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b8 : proposal.c8.Verified SmClassLabels.scheme proposal.c7.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b9 : proposal.c9.Verified SmClassLabels.scheme proposal.c8.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b10 : proposal.c10.Verified SmClassLabels.scheme proposal.c9.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b11 : proposal.c11.Verified SmClassLabels.scheme proposal.c10.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b12 : proposal.c12.Verified SmClassLabels.scheme proposal.c11.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b13 : proposal.c13.Verified SmClassLabels.scheme proposal.c12.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b14 : proposal.c14.Verified SmClassLabels.scheme proposal.c13.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b15 : proposal.c15.Verified SmClassLabels.scheme proposal.c14.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b16 : proposal.c16.Verified SmClassLabels.scheme proposal.c15.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b17 : proposal.c17.Verified SmClassLabels.scheme proposal.c16.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b18 : proposal.c18.Verified SmClassLabels.scheme proposal.c17.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b19 : proposal.c19.Verified SmClassLabels.scheme proposal.c18.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b20 : proposal.c20.Verified SmClassLabels.scheme proposal.c19.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b21 : proposal.c21.Verified SmClassLabels.scheme proposal.c20.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b22 : proposal.c22.Verified SmClassLabels.scheme proposal.c21.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b23 : proposal.c23.Verified SmClassLabels.scheme proposal.c22.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b24 : proposal.c24.Verified SmClassLabels.scheme proposal.c23.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b25 : proposal.c25.Verified SmClassLabels.scheme proposal.c24.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b26 : proposal.c26.Verified SmClassLabels.scheme proposal.c25.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b27 : proposal.c27.Verified SmClassLabels.scheme proposal.c26.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b28 : proposal.c28.Verified SmClassLabels.scheme proposal.c27.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b29 : proposal.c29.Verified SmClassLabels.scheme proposal.c28.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b30 : proposal.c30.Verified SmClassLabels.scheme proposal.c29.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b31 : proposal.c31.Verified SmClassLabels.scheme proposal.c30.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b32 : proposal.c32.Verified SmClassLabels.scheme proposal.c31.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b33 : proposal.c33.Verified SmClassLabels.scheme proposal.c32.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b34 : proposal.c34.Verified SmClassLabels.scheme proposal.c33.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b35 : proposal.c35.Verified SmClassLabels.scheme proposal.c34.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b36 : proposal.c36.Verified SmClassLabels.scheme proposal.c35.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b37 : proposal.c37.Verified SmClassLabels.scheme proposal.c36.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b38 : proposal.c38.Verified SmClassLabels.scheme proposal.c37.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b39 : proposal.c39.Verified SmClassLabels.scheme proposal.c38.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b40 : proposal.c40.Verified SmClassLabels.scheme proposal.c39.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b41 : proposal.c41.Verified SmClassLabels.scheme proposal.c40.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b42 : proposal.c42.Verified SmClassLabels.scheme proposal.c41.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b43 : proposal.c43.Verified SmClassLabels.scheme proposal.c42.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b44 : proposal.c44.Verified SmClassLabels.scheme proposal.c43.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b45 : proposal.c45.Verified SmClassLabels.scheme proposal.c44.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b46 : proposal.c46.Verified SmClassLabels.scheme proposal.c45.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b47 : proposal.c47.Verified SmClassLabels.scheme proposal.c46.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b48 : proposal.c48.Verified SmClassLabels.scheme proposal.c47.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b49 : proposal.c49.Verified SmClassLabels.scheme proposal.c48.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b50 : proposal.c50.Verified SmClassLabels.scheme proposal.c49.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b51 : proposal.c51.Verified SmClassLabels.scheme proposal.c50.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b52 : proposal.c52.Verified SmClassLabels.scheme proposal.c51.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b53 : proposal.c53.Verified SmClassLabels.scheme proposal.c52.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b54 : proposal.c54.Verified SmClassLabels.scheme proposal.c53.next := by
  unfold SmScanner.Piece.Verified
  kernel_rfl
theorem b55 : proposal.c55.Finished SmClassLabels.scheme proposal.c54.next := by
  unfold SmScanner.Piece.Finished
  kernel_rfl
theorem lex : SmClassLabels.lex body = .ok tokens :=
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
    (SmScanner.Piece.join b31
    (SmScanner.Piece.join b32
    (SmScanner.Piece.join b33
    (SmScanner.Piece.join b34
    (SmScanner.Piece.join b35
    (SmScanner.Piece.join b36
    (SmScanner.Piece.join b37
    (SmScanner.Piece.join b38
    (SmScanner.Piece.join b39
    (SmScanner.Piece.join b40
    (SmScanner.Piece.join b41
    (SmScanner.Piece.join b42
    (SmScanner.Piece.join b43
    (SmScanner.Piece.join b44
    (SmScanner.Piece.join b45
    (SmScanner.Piece.join b46
    (SmScanner.Piece.join b47
    (SmScanner.Piece.join b48
    (SmScanner.Piece.join b49
    (SmScanner.Piece.join b50
    (SmScanner.Piece.join b51
    (SmScanner.Piece.join b52
    (SmScanner.Piece.join b53
    (SmScanner.Piece.join b54
    (SmScanner.Piece.endOfInput b55))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem head : AsyncFromSync.take SmClassLabels.content tokens = some proposal.r0.input := by kernel_rfl
theorem read0 : SmClassLabels.segment 9 proposal.r0.input = some (proposal.r0.code,proposal.r1.input) := by kernel_rfl
theorem run0 : SmClassLabels.execute SmClassLabels.initial proposal.r0.code = some proposal.r1.before := by kernel_rfl
theorem read1 : SmClassLabels.segment 10 proposal.r1.input = some (proposal.r1.code,proposal.r2.input) := by kernel_rfl
theorem run1 : SmClassLabels.execute proposal.r1.before proposal.r1.code = some proposal.r2.before := by kernel_rfl
theorem read2 : SmClassLabels.segment 9 proposal.r2.input = some (proposal.r2.code,proposal.r3.input) := by kernel_rfl
theorem run2 : SmClassLabels.execute proposal.r2.before proposal.r2.code = some proposal.r3.before := by kernel_rfl
theorem read3 : SmClassLabels.segment 10 proposal.r3.input = some (proposal.r3.code,proposal.r4.input) := by kernel_rfl
theorem run3 : SmClassLabels.execute proposal.r3.before proposal.r3.code = some proposal.r4.before := by kernel_rfl
theorem read4 : SmClassLabels.segment 9 proposal.r4.input = some (proposal.r4.code,proposal.r5.input) := by kernel_rfl
theorem run4 : SmClassLabels.execute proposal.r4.before proposal.r4.code = some proposal.r5.before := by kernel_rfl
theorem read5 : SmClassLabels.segment 10 proposal.r5.input = some (proposal.r5.code,proposal.r6.input) := by kernel_rfl
theorem run5 : SmClassLabels.execute proposal.r5.before proposal.r5.code = some proposal.r6.before := by kernel_rfl
theorem read6 : SmClassLabels.segment 9 proposal.r6.input = some (proposal.r6.code,proposal.r7.input) := by kernel_rfl
theorem run6 : SmClassLabels.execute proposal.r6.before proposal.r6.code = some proposal.r7.before := by kernel_rfl
theorem read7 : SmClassLabels.segment 10 proposal.r7.input = some (proposal.r7.code,proposal.r8.input) := by kernel_rfl
theorem run7 : SmClassLabels.execute proposal.r7.before proposal.r7.code = some proposal.r8.before := by kernel_rfl
theorem read8 : SmClassLabels.segment 9 proposal.r8.input = some (proposal.r8.code,proposal.r9.input) := by kernel_rfl
theorem run8 : SmClassLabels.execute proposal.r8.before proposal.r8.code = some proposal.r9.before := by kernel_rfl
theorem read9 : SmClassLabels.segment 10 proposal.r9.input = some (proposal.r9.code,([] : JsProof.Test262.Runtime.Tokens)) := by kernel_rfl
theorem run9 : SmClassLabels.execute proposal.r9.before proposal.r9.code = some proposal.last := by kernel_rfl
theorem helper : proposal.last.helper = true := by kernel_rfl
theorem chain10 : SmClassLabels.Complete 1 [] proposal.last [] := SmClassLabels.Complete.nil helper
theorem chain9 : SmClassLabels.Complete 11 proposal.r9.input proposal.r9.before (proposal.r9.code ++ []) :=
  SmClassLabels.Complete.add read9 run9 chain10
theorem chain8 : SmClassLabels.Complete 20 proposal.r8.input proposal.r8.before (proposal.r8.code ++ proposal.r9.code ++ []) :=
  SmClassLabels.Complete.add read8 run8 chain9
theorem chain7 : SmClassLabels.Complete 30 proposal.r7.input proposal.r7.before (proposal.r7.code ++ proposal.r8.code ++ proposal.r9.code ++ []) :=
  SmClassLabels.Complete.add read7 run7 chain8
theorem chain6 : SmClassLabels.Complete 39 proposal.r6.input proposal.r6.before (proposal.r6.code ++ proposal.r7.code ++ proposal.r8.code ++ proposal.r9.code ++ []) :=
  SmClassLabels.Complete.add read6 run6 chain7
theorem chain5 : SmClassLabels.Complete 49 proposal.r5.input proposal.r5.before (proposal.r5.code ++ proposal.r6.code ++ proposal.r7.code ++ proposal.r8.code ++ proposal.r9.code ++ []) :=
  SmClassLabels.Complete.add read5 run5 chain6
theorem chain4 : SmClassLabels.Complete 58 proposal.r4.input proposal.r4.before (proposal.r4.code ++ proposal.r5.code ++ proposal.r6.code ++ proposal.r7.code ++ proposal.r8.code ++ proposal.r9.code ++ []) :=
  SmClassLabels.Complete.add read4 run4 chain5
theorem chain3 : SmClassLabels.Complete 68 proposal.r3.input proposal.r3.before (proposal.r3.code ++ proposal.r4.code ++ proposal.r5.code ++ proposal.r6.code ++ proposal.r7.code ++ proposal.r8.code ++ proposal.r9.code ++ []) :=
  SmClassLabels.Complete.add read3 run3 chain4
theorem chain2 : SmClassLabels.Complete 77 proposal.r2.input proposal.r2.before (proposal.r2.code ++ proposal.r3.code ++ proposal.r4.code ++ proposal.r5.code ++ proposal.r6.code ++ proposal.r7.code ++ proposal.r8.code ++ proposal.r9.code ++ []) :=
  SmClassLabels.Complete.add read2 run2 chain3
theorem chain1 : SmClassLabels.Complete 87 proposal.r1.input proposal.r1.before (proposal.r1.code ++ proposal.r2.code ++ proposal.r3.code ++ proposal.r4.code ++ proposal.r5.code ++ proposal.r6.code ++ proposal.r7.code ++ proposal.r8.code ++ proposal.r9.code ++ []) :=
  SmClassLabels.Complete.add read1 run1 chain2
theorem chain0 : SmClassLabels.Complete 96 proposal.r0.input SmClassLabels.initial (proposal.r0.code ++ proposal.r1.code ++ proposal.r2.code ++ proposal.r3.code ++ proposal.r4.code ++ proposal.r5.code ++ proposal.r6.code ++ proposal.r7.code ++ proposal.r8.code ++ proposal.r9.code ++ []) :=
  SmClassLabels.Complete.add read0 run0 chain1
def program : SmClassLabels.Program := proposal.r0.code ++ proposal.r1.code ++ proposal.r2.code ++ proposal.r3.code ++ proposal.r4.code ++ proposal.r5.code ++ proposal.r6.code ++ proposal.r7.code ++ proposal.r8.code ++ proposal.r9.code ++ []
theorem ends : SmClassLabels.ending program = true := by kernel_rfl
theorem checked : SmClassLabels.parse tokens = some program ∧ SmClassLabels.approved program = true :=
  SmClassLabels.checked head chain0 ends
theorem proved : ∀ strict, SmClassLabels.Pass strict (script strict raw) :=
  SmClassLabels.verified bind comment lex checked.1 checked.2

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
