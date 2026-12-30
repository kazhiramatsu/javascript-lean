namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × RegExpReferences.Program × Nat × Nat := regExpReferencesSnapshot% "Case0.body"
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
theorem parse : RegExpReferences.parse tokens = some program := by kernel_rfl
def rest1 := program.drop 2
theorem piece0 : RegExpReferences.every (program.take 2) = true := by kernel_rfl
def rest2 := rest1.drop 2
theorem piece1 : RegExpReferences.every (rest1.take 2) = true := by kernel_rfl
def rest3 := rest2.drop 2
theorem piece2 : RegExpReferences.every (rest2.take 2) = true := by kernel_rfl
def rest4 := rest3.drop 2
theorem piece3 : RegExpReferences.every (rest3.take 2) = true := by kernel_rfl
def rest5 := rest4.drop 2
theorem piece4 : RegExpReferences.every (rest4.take 2) = true := by kernel_rfl
def rest6 := rest5.drop 2
theorem piece5 : RegExpReferences.every (rest5.take 2) = true := by kernel_rfl
def rest7 := rest6.drop 2
theorem piece6 : RegExpReferences.every (rest6.take 2) = true := by kernel_rfl
def rest8 := rest7.drop 2
theorem piece7 : RegExpReferences.every (rest7.take 2) = true := by kernel_rfl
def rest9 := rest8.drop 2
theorem piece8 : RegExpReferences.every (rest8.take 2) = true := by kernel_rfl
def rest10 := rest9.drop 2
theorem piece9 : RegExpReferences.every (rest9.take 2) = true := by kernel_rfl
def rest11 := rest10.drop 2
theorem piece10 : RegExpReferences.every (rest10.take 2) = true := by kernel_rfl
def rest12 := rest11.drop 2
theorem piece11 : RegExpReferences.every (rest11.take 2) = true := by kernel_rfl
def rest13 := rest12.drop 2
theorem piece12 : RegExpReferences.every (rest12.take 2) = true := by kernel_rfl
def rest14 := rest13.drop 2
theorem piece13 : RegExpReferences.every (rest13.take 2) = true := by kernel_rfl
theorem remaining : RegExpReferences.every rest14 = true := by kernel_rfl
theorem nonempty : (!program.isEmpty) = true := by kernel_rfl
theorem evaluated : RegExpReferences.check program = true :=
  RegExpReferences.checked_all nonempty
    (RegExpReferences.join_checks (xs := program) (n := 2) piece0
      (RegExpReferences.join_checks (xs := rest1) (n := 2) piece1
      (RegExpReferences.join_checks (xs := rest2) (n := 2) piece2
      (RegExpReferences.join_checks (xs := rest3) (n := 2) piece3
      (RegExpReferences.join_checks (xs := rest4) (n := 2) piece4
      (RegExpReferences.join_checks (xs := rest5) (n := 2) piece5
      (RegExpReferences.join_checks (xs := rest6) (n := 2) piece6
      (RegExpReferences.join_checks (xs := rest7) (n := 2) piece7
      (RegExpReferences.join_checks (xs := rest8) (n := 2) piece8
      (RegExpReferences.join_checks (xs := rest9) (n := 2) piece9
      (RegExpReferences.join_checks (xs := rest10) (n := 2) piece10
      (RegExpReferences.join_checks (xs := rest11) (n := 2) piece11
      (RegExpReferences.join_checks (xs := rest12) (n := 2) piece12
      (RegExpReferences.join_checks (xs := rest13) (n := 2) piece13
      remaining))))))))))))))
theorem proved : ∀ strict, RegExpReferences.Pass strict (script strict raw) :=
  fun strict => RegExpReferences.pass_cut (strict := strict) bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
