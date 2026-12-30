namespace Case0
open RegExpBorrowedText

def header := include_str "Case0.header"
def body := include_str "Case0.body"
def raw := include_str "Case0.raw"
def proposal : String × String × Option RegExpTextScan.Tokens × Option RegExpTextScan.Tokens ×
    RegExpTextScan.Tokens × RegExpExecColumns.Program × List RegExpBorrowedText.Replay.Delta × Nat × Nat := regExpExecColumnsSnapshot% "Case0.body"
def tokens := proposal.2.2.2.2.1
def program := proposal.2.2.2.2.2.1
def hints := proposal.2.2.2.2.2.2.1
def sizes := proposal.2.2.2.2.2.2.2

theorem bind : raw = header ++ body := rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem splitText : body = proposal.1 ++ proposal.2.1 := by kernel_rfl
theorem width : proposal.1.utf8ByteSize = sizes.1 := by kernel_rfl
theorem suffix : proposal.2.1.utf8ByteSize = sizes.2 := by kernel_rfl
theorem start : RegExpTextScan.initial sizes.1 proposal.1 = proposal.2.2.1 := by kernel_rfl
theorem continuation :
    RegExpTextScan.continuation sizes.1 sizes.2 proposal.2.1 = proposal.2.2.2.1 := by kernel_rfl
theorem left : RegExpTextScan.first proposal.1 = proposal.2.2.1 :=
  RegExpTextScan.first_width width start
theorem right : RegExpTextScan.second proposal.1 proposal.2.1 = proposal.2.2.2.1 :=
  RegExpTextScan.second_offset width suffix continuation
theorem joined : RegExpTextScan.combine proposal.2.2.1 proposal.2.2.2.1 = .ok tokens := by kernel_rfl
theorem lex : RegExpTextScan.lexCut proposal.1 proposal.2.1 body = .ok tokens :=
  RegExpTextScan.lex_stages splitText left right joined
theorem parse : RegExpExecColumns.parse tokens = some program := by kernel_rfl
theorem row0 : Replay.Link RegExpExecColumns.step program hints 0 := by
  unfold Replay.Link
  kernel_rfl

theorem row1 : Replay.Link RegExpExecColumns.step program hints 1 := by
  unfold Replay.Link
  kernel_rfl

theorem row2 : Replay.Link RegExpExecColumns.step program hints 2 := by
  unfold Replay.Link
  kernel_rfl

theorem row3 : Replay.Link RegExpExecColumns.step program hints 3 := by
  unfold Replay.Link
  kernel_rfl

theorem row4 : Replay.Link RegExpExecColumns.step program hints 4 := by
  unfold Replay.Link
  kernel_rfl

theorem row5 : Replay.Link RegExpExecColumns.step program hints 5 := by
  unfold Replay.Link
  kernel_rfl

theorem row6 : Replay.Link RegExpExecColumns.step program hints 6 := by
  unfold Replay.Link
  kernel_rfl

theorem row7 : Replay.Link RegExpExecColumns.step program hints 7 := by
  unfold Replay.Link
  kernel_rfl

theorem row8 : Replay.Link RegExpExecColumns.step program hints 8 := by
  unfold Replay.Link
  kernel_rfl

theorem row9 : Replay.Link RegExpExecColumns.step program hints 9 := by
  unfold Replay.Link
  kernel_rfl

theorem row10 : Replay.Link RegExpExecColumns.step program hints 10 := by
  unfold Replay.Link
  kernel_rfl

theorem row11 : Replay.Link RegExpExecColumns.step program hints 11 := by
  unfold Replay.Link
  kernel_rfl

theorem row12 : Replay.Link RegExpExecColumns.step program hints 12 := by
  unfold Replay.Link
  kernel_rfl

theorem row13 : Replay.Link RegExpExecColumns.step program hints 13 := by
  unfold Replay.Link
  kernel_rfl

theorem evaluated : RegExpExecColumns.check program = true := by
  apply Replay.checked (ds := hints)
  refine Replay.next row0 ?_
  refine Replay.next row1 ?_
  refine Replay.next row2 ?_
  refine Replay.next row3 ?_
  refine Replay.next row4 ?_
  refine Replay.next row5 ?_
  refine Replay.next row6 ?_
  refine Replay.next row7 ?_
  refine Replay.next row8 ?_
  refine Replay.next row9 ?_
  refine Replay.next row10 ?_
  refine Replay.next row11 ?_
  refine Replay.next row12 ?_
  refine Replay.next row13 ?_
  unfold Replay.Tail
  kernel_rfl
theorem proved : ∀ strict, RegExpExecColumns.Pass strict (script strict raw) :=
  fun strict => RegExpExecColumns.pass_cut (strict := strict) bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
