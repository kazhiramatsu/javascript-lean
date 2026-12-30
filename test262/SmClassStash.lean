namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × SmClassStash.Program :=
  smClassStash% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : SmClassStash.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : SmClassStash.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : SmClassStash.approved proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, SmClassStash.Pass strict (script strict raw) :=
  SmClassStash.verified bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
