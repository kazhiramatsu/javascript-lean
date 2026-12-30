namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × SmSuperSyntax.Program :=
  smSuperSyntax% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : SmSuperSyntax.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : SmSuperSyntax.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : SmSuperSyntax.approved false proposal.2 = true := by kernel_rfl
theorem tight : SmSuperSyntax.approved true proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, SmSuperSyntax.Pass strict (script strict raw) :=
  SmSuperSyntax.both bind comment lex parse evaluated tight

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
