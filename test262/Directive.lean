namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : WhiteLex.Tokens × Directive.Program :=
  directive% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : Directive.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : Directive.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : Directive.approved proposal.2 = true := by kernel_rfl
theorem proved : Directive.Pass false (script false raw) :=
  Directive.verified bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
