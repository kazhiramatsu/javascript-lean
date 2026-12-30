namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × HarnessFacts.Program :=
  harnessFacts% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : HarnessFacts.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : HarnessFacts.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : HarnessFacts.approved .locale proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, HarnessFacts.Pass .locale strict (script strict raw) :=
  HarnessFacts.verified bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
