namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : MathSumClose.Tokens × MathSumClose.Program :=
  mathSumClose% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : MathSumClose.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : MathSumClose.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : MathSumClose.approved proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, MathSumClose.Pass strict (script strict raw) :=
  MathSumClose.verified bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
