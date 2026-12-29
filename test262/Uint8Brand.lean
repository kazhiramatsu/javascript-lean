namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × Uint8Brand.Program :=
  uint8Brand% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : Uint8Brand.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : Uint8Brand.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : Uint8Brand.approved proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, Uint8Brand.Pass strict (script strict raw) :=
  Uint8Brand.verified bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
