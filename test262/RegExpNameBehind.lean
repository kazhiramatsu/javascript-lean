namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × RegExpNameBehind.Program × Nat × Nat := regExpNameBehindSnapshot% "Case0.body"
def tokens := proposal.2.2.2.2.1
def program := proposal.2.2.2.2.2.1
def sizes := proposal.2.2.2.2.2.2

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
theorem parse : RegExpNameBehind.parse tokens = some program := by kernel_rfl
def rest1 := program.drop 2
theorem piece0 : RegExpNameBehind.every (program.take 2) = true := by kernel_rfl
def rest2 := rest1.drop 2
theorem piece1 : RegExpNameBehind.every (rest1.take 2) = true := by kernel_rfl
def rest3 := rest2.drop 2
theorem piece2 : RegExpNameBehind.every (rest2.take 2) = true := by kernel_rfl
def rest4 := rest3.drop 2
theorem piece3 : RegExpNameBehind.every (rest3.take 2) = true := by kernel_rfl
def rest5 := rest4.drop 2
theorem piece4 : RegExpNameBehind.every (rest4.take 2) = true := by kernel_rfl
def rest6 := rest5.drop 2
theorem piece5 : RegExpNameBehind.every (rest5.take 2) = true := by kernel_rfl
def rest7 := rest6.drop 2
theorem piece6 : RegExpNameBehind.every (rest6.take 2) = true := by kernel_rfl
def rest8 := rest7.drop 2
theorem piece7 : RegExpNameBehind.every (rest7.take 2) = true := by kernel_rfl
def rest9 := rest8.drop 2
theorem piece8 : RegExpNameBehind.every (rest8.take 2) = true := by kernel_rfl
def rest10 := rest9.drop 2
theorem piece9 : RegExpNameBehind.every (rest9.take 2) = true := by kernel_rfl
def rest11 := rest10.drop 2
theorem piece10 : RegExpNameBehind.every (rest10.take 2) = true := by kernel_rfl
def rest12 := rest11.drop 2
theorem piece11 : RegExpNameBehind.every (rest11.take 2) = true := by kernel_rfl
theorem remaining : RegExpNameBehind.every rest12 = true := by kernel_rfl
theorem nonempty : (!program.isEmpty) = true := by kernel_rfl
theorem evaluated : RegExpNameBehind.check program = true :=
  RegExpNameBehind.checked_all nonempty
      (RegExpNameBehind.join_checks (xs := program) (n := 2) piece0
      (RegExpNameBehind.join_checks (xs := rest1) (n := 2) piece1
      (RegExpNameBehind.join_checks (xs := rest2) (n := 2) piece2
      (RegExpNameBehind.join_checks (xs := rest3) (n := 2) piece3
      (RegExpNameBehind.join_checks (xs := rest4) (n := 2) piece4
      (RegExpNameBehind.join_checks (xs := rest5) (n := 2) piece5
      (RegExpNameBehind.join_checks (xs := rest6) (n := 2) piece6
      (RegExpNameBehind.join_checks (xs := rest7) (n := 2) piece7
      (RegExpNameBehind.join_checks (xs := rest8) (n := 2) piece8
      (RegExpNameBehind.join_checks (xs := rest9) (n := 2) piece9
      (RegExpNameBehind.join_checks (xs := rest10) (n := 2) piece10
      (RegExpNameBehind.join_checks (xs := rest11) (n := 2) piece11
      remaining))))))))))))
theorem proved : ∀ strict, RegExpNameBehind.Pass strict (script strict raw) :=
  fun strict => RegExpNameBehind.pass_cut (strict := strict) bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
