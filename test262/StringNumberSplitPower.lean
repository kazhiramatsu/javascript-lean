namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : String × String × Option Lex.Tokens × Option Lex.Tokens ×
    Lex.Tokens × StringNumberSplitPower.Program × Nat × Nat := stringNumberSplitPowerSnapshot% "Case0.body"
def tokens := proposal.2.2.2.2.1
def program := proposal.2.2.2.2.2.1
def sizes := proposal.2.2.2.2.2.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem splitText : body = proposal.1 ++ proposal.2.1 := by kernel_rfl
theorem width : proposal.1.utf8ByteSize = sizes.1 := by kernel_rfl
theorem suffix : proposal.2.1.utf8ByteSize = sizes.2 := by kernel_rfl
theorem start : StringSplitPowerScan.initial sizes.1 proposal.1 = proposal.2.2.1 := by kernel_rfl
theorem continuation :
    StringSplitPowerScan.continuation sizes.1 sizes.2 proposal.2.1 = proposal.2.2.2.1 := by kernel_rfl
theorem left : StringSplitPowerScan.first proposal.1 = proposal.2.2.1 :=
  StringSplitPowerScan.first_width width start
theorem right : StringSplitPowerScan.second proposal.1 proposal.2.1 = proposal.2.2.2.1 :=
  StringSplitPowerScan.second_offset width suffix continuation
theorem joined : StringSplitPowerScan.combine proposal.2.2.1 proposal.2.2.2.1 = .ok tokens := by kernel_rfl
theorem lex : StringSplitPowerScan.lexCut proposal.1 proposal.2.1 body = .ok tokens :=
  StringSplitPowerScan.lex_stages splitText left right joined
theorem parse : StringNumberSplitPower.parse tokens = some program := by kernel_rfl
theorem uses : StringNumberSplitPower.operands program = EXPECT_POWER := by kernel_rfl
theorem evaluated : StringNumberSplitPower.check program = true := by kernel_rfl
theorem proved : ∀ strict, StringNumberSplitPower.Pass EXPECT_POWER strict (script strict raw) :=
  fun strict => StringNumberSplitPower.pass_cut (strict := strict) bind comment lex parse uses evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
