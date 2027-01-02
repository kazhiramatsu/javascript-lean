namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × RegExpExecArguments.Program × Nat × Nat := regExpExecArgumentsSnapshot% "Case0.body"
def tokens := proposal.2.2.2.2.1
def program := proposal.2.2.2.2.2.1
def sizes := proposal.2.2.2.2.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem splitText : body = proposal.1 ++ proposal.2.1 := by kernel_rfl
theorem width : proposal.1.utf8ByteSize = sizes.1 := by kernel_rfl
theorem suffix : proposal.2.1.utf8ByteSize = sizes.2 := by kernel_rfl
theorem start : RegExpWordScan.initial sizes.1 proposal.1 = proposal.2.2.1 := by kernel_rfl
theorem continuation :
    RegExpWordScan.continuation sizes.1 sizes.2 proposal.2.1 = proposal.2.2.2.1 := by kernel_rfl
theorem left : RegExpWordScan.first proposal.1 = proposal.2.2.1 :=
  RegExpWordScan.first_width width start
theorem right : RegExpWordScan.second proposal.1 proposal.2.1 = proposal.2.2.2.1 :=
  RegExpWordScan.second_offset width suffix continuation
theorem joined : RegExpWordScan.combine proposal.2.2.1 proposal.2.2.2.1 = .ok tokens := by kernel_rfl
theorem lex : RegExpWordScan.lexCut proposal.1 proposal.2.1 body = .ok tokens :=
  RegExpWordScan.lex_stages splitText left right joined
theorem parse : RegExpExecArguments.parse tokens = some program := by kernel_rfl
theorem evaluated : RegExpExecArguments.check program = true := by kernel_rfl
theorem proved : ∀ strict, RegExpExecArguments.Pass strict (script strict raw) :=
  fun strict => RegExpExecArguments.pass_cut (strict := strict) bind comment lex parse evaluated

theorem composed : ∀ strict, RegExpExecArguments.CallFlow.CheckedPass strict (script strict raw) :=
  fun strict => RegExpExecArguments.CallFlow.checked_pass (strict := strict) bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
