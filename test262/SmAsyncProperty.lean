namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × SmAsyncProperty.Program :=
  smAsyncProperty% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : SmAsyncProperty.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : SmAsyncProperty.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : SmAsyncProperty.approved proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, SmAsyncProperty.Pass strict (script strict raw) :=
  SmAsyncProperty.verified bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
