namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × SmStrictLength.Program :=
  smStrictLength% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : SmStrictLength.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : SmStrictLength.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : SmStrictLength.approved false proposal.2 = true := by kernel_rfl
theorem tight : SmStrictLength.approved true proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, SmStrictLength.Pass strict (script strict raw) :=
  SmStrictLength.both bind comment lex parse evaluated tight

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
