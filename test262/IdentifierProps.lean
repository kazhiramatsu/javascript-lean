namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def proposal : IdentifierProps.Parts.Source false × IdentifierProps.Program :=
  identifierProps% "Case0.body"
def body := proposal.1.body

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IdentifierProps.lex body = .ok proposal.1.tokens :=
  IdentifierProps.Parts.lexed proposal.1
theorem parse : IdentifierProps.parse proposal.1.tokens = some proposal.2 := by kernel_rfl
theorem evaluated : IdentifierProps.approved proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, IdentifierProps.Pass strict (script strict raw) :=
  IdentifierProps.verified bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
