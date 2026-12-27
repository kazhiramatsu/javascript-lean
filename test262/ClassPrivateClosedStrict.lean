namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ClassPrivateClosed.Tokens × ClassPrivateClosed.Program :=
  classPrivateClosedStrictSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ClassPrivateClosed.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ClassPrivateClosed.parse proposal.1 = some proposal.2 := by kernel_rfl
def message : String := OBSERVED_MESSAGE

theorem evaluated : proposal.2.check message = true := by kernel_rfl
theorem diagnostic : ClassPrivateClosed.Diagnostic (script true raw) message :=
  ClassPrivateClosed.diagnostic bind comment lex parse evaluated

end Case0
#print axioms Case0.diagnostic
#eval echo Case0.raw
