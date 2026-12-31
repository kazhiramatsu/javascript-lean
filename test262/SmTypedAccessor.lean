namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × SmTypedAccessor.Program :=
  smTypedAccessor% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : SmTypedAccessor.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : SmTypedAccessor.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem helper : proposal.2.needsRealm = false := by kernel_rfl
theorem evaluated : SmTypedAccessor.approved proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, SmTypedAccessor.Pass false strict (script strict raw) :=
  SmTypedAccessor.verified bind comment lex parse helper evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
