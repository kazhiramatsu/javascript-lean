namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AsyncActivation.Tokens :=
  activationFaultSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncActivation.lexAll body = .ok proposal := by kernel_rfl
theorem parse : AsyncActivation.parseFault proposal = some true := by kernel_rfl
theorem evaluated : AsyncActivation.parse proposal = none := by kernel_rfl
theorem diagnostic : ∀ strict, AsyncActivation.Diagnostic strict (script strict raw) :=
  AsyncActivation.diagnostic bind comment lex parse evaluated

end Case0
#print axioms Case0.diagnostic
#eval echo Case0.raw
