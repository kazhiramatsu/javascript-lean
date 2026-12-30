namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × ErmDiscard.Program :=
  ermDiscard% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ErmDiscard.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : ErmDiscard.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ErmDiscard.approved proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ErmDiscard.Pass strict (script strict raw) :=
  ErmDiscard.verified bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
