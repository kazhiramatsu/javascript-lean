namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × RegExpExecMatrix.Program × Nat × Nat := regExpExecMatrixSnapshot% "Case0.body"
def tokens := proposal.2.2.2.2.1
def program := proposal.2.2.2.2.2.1
def sizes := proposal.2.2.2.2.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem splitText : body = proposal.1 ++ proposal.2.1 := by kernel_rfl
theorem width : proposal.1.utf8ByteSize = sizes.1 := by kernel_rfl
theorem suffix : proposal.2.1.utf8ByteSize = sizes.2 := by kernel_rfl
theorem start : RegExpGuardScan.initial sizes.1 proposal.1 = proposal.2.2.1 := by kernel_rfl
theorem continuation :
    RegExpGuardScan.continuation sizes.1 sizes.2 proposal.2.1 = proposal.2.2.2.1 := by kernel_rfl
theorem left : RegExpGuardScan.first proposal.1 = proposal.2.2.1 :=
  RegExpGuardScan.first_width width start
theorem right : RegExpGuardScan.second proposal.1 proposal.2.1 = proposal.2.2.2.1 :=
  RegExpGuardScan.second_offset width suffix continuation
theorem joined : RegExpGuardScan.combine proposal.2.2.1 proposal.2.2.2.1 = .ok tokens := by kernel_rfl
theorem lex : RegExpGuardScan.lexCut proposal.1 proposal.2.1 body = .ok tokens :=
  RegExpGuardScan.lex_stages splitText left right joined
theorem parse : RegExpExecMatrix.parse tokens = some program := by kernel_rfl
theorem evaluated : RegExpExecMatrix.check program = true := regExpExecMatrixRows% "Case0.body"
theorem proved : ∀ strict, RegExpExecMatrix.Pass strict (script strict raw) :=
  fun strict => RegExpExecMatrix.pass_cut (strict := strict) bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
