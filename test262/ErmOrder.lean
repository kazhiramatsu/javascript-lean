namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × ErmOrder.Program :=
  ermOrder% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ErmOrder.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : ErmOrder.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ErmOrder.approved proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ErmOrder.Pass strict (script strict raw) :=
  ErmOrder.verified bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
