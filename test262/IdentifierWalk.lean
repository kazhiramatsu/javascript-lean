namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : WhiteLex.Tokens × IdentifierWalk.Program :=
  identifierWalk% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IdentifierWalk.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : IdentifierWalk.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : IdentifierWalk.approved none proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, IdentifierWalk.Pass none strict (script strict raw) :=
  fun strict => IdentifierWalk.verified bind comment lex parse evaluated strict (.inl rfl)

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
