namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × SmClassProperty.Program :=
  smClassProperty% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : SmClassProperty.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : SmClassProperty.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : SmClassProperty.approved proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, SmClassProperty.Pass strict (script strict raw) :=
  SmClassProperty.verified bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
