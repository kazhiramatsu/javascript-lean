namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × RegExpMatchDepth.Program × Nat × Nat := regExpMatchDepthSnapshot% "Case0.body"
def tokens := proposal.2.2.2.2.1
def program := proposal.2.2.2.2.2.1
def sizes := proposal.2.2.2.2.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem splitText : body = proposal.1 ++ proposal.2.1 := by kernel_rfl
theorem width : proposal.1.utf8ByteSize = sizes.1 := by kernel_rfl
theorem suffix : proposal.2.1.utf8ByteSize = sizes.2 := by kernel_rfl
theorem start : RegExpUnicodeScan.initial sizes.1 proposal.1 = proposal.2.2.1 := by kernel_rfl
theorem continuation :
    RegExpUnicodeScan.continuation sizes.1 sizes.2 proposal.2.1 = proposal.2.2.2.1 := by kernel_rfl
theorem left : RegExpUnicodeScan.first proposal.1 = proposal.2.2.1 :=
  RegExpUnicodeScan.first_width width start
theorem right : RegExpUnicodeScan.second proposal.1 proposal.2.1 = proposal.2.2.2.1 :=
  RegExpUnicodeScan.second_offset width suffix continuation
theorem joined : RegExpUnicodeScan.combine proposal.2.2.1 proposal.2.2.2.1 = .ok tokens := by kernel_rfl
theorem lex : RegExpUnicodeScan.lexCut proposal.1 proposal.2.1 body = .ok tokens :=
  RegExpUnicodeScan.lex_stages splitText left right joined
theorem parse : RegExpMatchDepth.parse tokens = some program := by kernel_rfl
def rest1 := program.drop 2
theorem piece0 : RegExpMatchDepth.every (program.take 2) = true := by kernel_rfl
def rest2 := rest1.drop 2
theorem piece1 : RegExpMatchDepth.every (rest1.take 2) = true := by kernel_rfl
def rest3 := rest2.drop 2
theorem piece2 : RegExpMatchDepth.every (rest2.take 2) = true := by kernel_rfl
def rest4 := rest3.drop 1
theorem piece3 : RegExpMatchDepth.every (rest3.take 1) = true := by kernel_rfl
def rest5 := rest4.drop 1
theorem piece4 : RegExpMatchDepth.every (rest4.take 1) = true := by kernel_rfl
def rest6 := rest5.drop 3
theorem piece5 : RegExpMatchDepth.every (rest5.take 3) = true := by kernel_rfl
def rest7 := rest6.drop 3
theorem piece6 : RegExpMatchDepth.every (rest6.take 3) = true := by kernel_rfl
def rest8 := rest7.drop 2
theorem piece7 : RegExpMatchDepth.every (rest7.take 2) = true := by kernel_rfl
def rest9 := rest8.drop 2
theorem piece8 : RegExpMatchDepth.every (rest8.take 2) = true := by kernel_rfl
theorem remaining : RegExpMatchDepth.every rest9 = true := by kernel_rfl
theorem nonempty : (!program.isEmpty) = true := by kernel_rfl
theorem evaluated : RegExpMatchDepth.check program = true :=
  RegExpMatchDepth.checked_all nonempty
    (RegExpMatchDepth.join_checks (xs := program) (n := 2) piece0
      (RegExpMatchDepth.join_checks (xs := rest1) (n := 2) piece1
      (RegExpMatchDepth.join_checks (xs := rest2) (n := 2) piece2
      (RegExpMatchDepth.join_checks (xs := rest3) (n := 1) piece3
      (RegExpMatchDepth.join_checks (xs := rest4) (n := 1) piece4
      (RegExpMatchDepth.join_checks (xs := rest5) (n := 3) piece5
      (RegExpMatchDepth.join_checks (xs := rest6) (n := 3) piece6
      (RegExpMatchDepth.join_checks (xs := rest7) (n := 2) piece7
      (RegExpMatchDepth.join_checks (xs := rest8) (n := 2) piece8
      remaining)))))))))
theorem proved : ∀ strict, RegExpMatchDepth.Pass strict (script strict raw) :=
  fun strict => RegExpMatchDepth.pass_cut (strict := strict) bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
