namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × RegExpIndexCounter.Program × Nat × Nat := regExpIndexCounterSnapshot% "Case0.body"
def tokens := proposal.2.2.2.2.1
def program := proposal.2.2.2.2.2.1
def sizes := proposal.2.2.2.2.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem splitText : body = proposal.1 ++ proposal.2.1 := by kernel_rfl
theorem width : proposal.1.utf8ByteSize = sizes.1 := by kernel_rfl
theorem suffix : proposal.2.1.utf8ByteSize = sizes.2 := by kernel_rfl
theorem start : RegExpIndexCounterScan.initial sizes.1 proposal.1 = proposal.2.2.1 := by kernel_rfl
theorem continuation :
    RegExpIndexCounterScan.continuation sizes.1 sizes.2 proposal.2.1 = proposal.2.2.2.1 := by kernel_rfl
theorem left : RegExpIndexCounterScan.first proposal.1 = proposal.2.2.1 :=
  RegExpIndexCounterScan.first_width width start
theorem right : RegExpIndexCounterScan.second proposal.1 proposal.2.1 = proposal.2.2.2.1 :=
  RegExpIndexCounterScan.second_offset width suffix continuation
theorem joined : RegExpIndexCounterScan.combine proposal.2.2.1 proposal.2.2.2.1 = .ok tokens := by kernel_rfl
theorem lex : RegExpIndexCounterScan.lexCut proposal.1 proposal.2.1 body = .ok tokens :=
  RegExpIndexCounterScan.lex_stages splitText left right joined
theorem parse : RegExpIndexCounter.parse tokens = some program := by kernel_rfl
theorem evaluated : RegExpIndexCounter.check program = true := by kernel_rfl
theorem proved : ∀ strict, RegExpIndexCounter.Pass strict (script strict raw) :=
  fun strict => RegExpIndexCounter.pass_cut (strict := strict) bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
