namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : NumericWrappers.Tokens × NumericWrappers.Program :=
  numericWrappers% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : NumericWrappers.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : NumericWrappers.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : NumericWrappers.approved proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, NumericWrappers.Pass strict (script strict raw) :=
  NumericWrappers.verified bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
