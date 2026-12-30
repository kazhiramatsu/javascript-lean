namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × SmStrictPrologue.Program :=
  smStrictPrologue% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : SmStrictPrologue.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : SmStrictPrologue.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : SmStrictPrologue.approved true proposal.2 = true := by kernel_rfl
theorem proved : SmStrictPrologue.Pass true false (script false raw) :=
  SmStrictPrologue.verified bind comment lex parse evaluated false (.inr rfl)

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
