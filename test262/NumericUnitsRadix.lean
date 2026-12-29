namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × NumericUnits.Program :=
  numericUnits% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : NumericUnits.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : NumericUnits.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2 = .integer := by kernel_rfl
theorem diagnostic : ∀ strict, NumericUnits.Pass .integer strict (script strict raw) :=
  NumericUnits.verified bind comment lex (parse.trans (congrArg some evaluated))

end Case0
#print axioms Case0.diagnostic
#eval echo Case0.raw
