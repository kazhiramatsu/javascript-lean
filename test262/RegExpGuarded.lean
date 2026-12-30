namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × RegExpGuarded.Program × List RegExpGuarded.Replay.Delta × Nat × Nat := regExpGuardedSnapshot% "Case0.body"
def tokens := proposal.2.2.2.2.1
def program := proposal.2.2.2.2.2.1
def hints := proposal.2.2.2.2.2.2.1
def sizes := proposal.2.2.2.2.2.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem splitText : body = proposal.1 ++ proposal.2.1 := by kernel_rfl
theorem width : proposal.1.utf8ByteSize = sizes.1 := by kernel_rfl
theorem suffix : proposal.2.1.utf8ByteSize = sizes.2 := by kernel_rfl
theorem start : RegExpScan.initial sizes.1 proposal.1 = proposal.2.2.1 := by kernel_rfl
theorem continuation :
    RegExpScan.continuation sizes.1 sizes.2 proposal.2.1 = proposal.2.2.2.1 := by kernel_rfl
theorem left : RegExpScan.first proposal.1 = proposal.2.2.1 :=
  RegExpScan.first_width width start
theorem right : RegExpScan.second proposal.1 proposal.2.1 = proposal.2.2.2.1 :=
  RegExpScan.second_offset width suffix continuation
theorem joined : RegExpScan.combine proposal.2.2.1 proposal.2.2.2.1 = .ok tokens := by kernel_rfl
theorem lex : RegExpScan.lexCut proposal.1 proposal.2.1 body = .ok tokens :=
  RegExpScan.lex_stages splitText left right joined
theorem parse : RegExpGuarded.parse tokens = some program := by kernel_rfl
theorem row0 : RegExpGuarded.Replay.Link program hints 0 := by
  unfold RegExpGuarded.Replay.Link
  kernel_rfl

theorem row1 : RegExpGuarded.Replay.Link program hints 1 := by
  unfold RegExpGuarded.Replay.Link
  kernel_rfl

theorem row2 : RegExpGuarded.Replay.Link program hints 2 := by
  unfold RegExpGuarded.Replay.Link
  kernel_rfl

theorem row3 : RegExpGuarded.Replay.Link program hints 3 := by
  unfold RegExpGuarded.Replay.Link
  kernel_rfl

theorem row4 : RegExpGuarded.Replay.Link program hints 4 := by
  unfold RegExpGuarded.Replay.Link
  kernel_rfl

theorem row5 : RegExpGuarded.Replay.Link program hints 5 := by
  unfold RegExpGuarded.Replay.Link
  kernel_rfl

theorem row6 : RegExpGuarded.Replay.Link program hints 6 := by
  unfold RegExpGuarded.Replay.Link
  kernel_rfl

theorem row7 : RegExpGuarded.Replay.Link program hints 7 := by
  unfold RegExpGuarded.Replay.Link
  kernel_rfl

theorem row8 : RegExpGuarded.Replay.Link program hints 8 := by
  unfold RegExpGuarded.Replay.Link
  kernel_rfl

theorem row9 : RegExpGuarded.Replay.Link program hints 9 := by
  unfold RegExpGuarded.Replay.Link
  kernel_rfl

theorem row10 : RegExpGuarded.Replay.Link program hints 10 := by
  unfold RegExpGuarded.Replay.Link
  kernel_rfl

theorem evaluated : RegExpGuarded.check program = true := by
  apply RegExpGuarded.Replay.checked (ds := hints)
  refine RegExpGuarded.Replay.next row0 ?_
  refine RegExpGuarded.Replay.next row1 ?_
  refine RegExpGuarded.Replay.next row2 ?_
  refine RegExpGuarded.Replay.next row3 ?_
  refine RegExpGuarded.Replay.next row4 ?_
  refine RegExpGuarded.Replay.next row5 ?_
  refine RegExpGuarded.Replay.next row6 ?_
  refine RegExpGuarded.Replay.next row7 ?_
  refine RegExpGuarded.Replay.next row8 ?_
  refine RegExpGuarded.Replay.next row9 ?_
  refine RegExpGuarded.Replay.next row10 ?_
  unfold RegExpGuarded.Replay.Tail
  kernel_rfl
theorem proved : ∀ strict, RegExpGuarded.Pass strict (script strict raw) :=
  fun strict => RegExpGuarded.pass_cut (strict := strict) bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
