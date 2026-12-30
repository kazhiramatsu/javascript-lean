namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × SmStrictBindings.Program :=
  smStrictBindings% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : SmStrictBindings.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : SmStrictBindings.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : SmStrictBindings.approved false proposal.2 = true := by kernel_rfl
theorem tight : SmStrictBindings.approved true proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, SmStrictBindings.Pass strict (script strict raw) :=
  SmStrictBindings.both bind comment lex parse evaluated tight

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
