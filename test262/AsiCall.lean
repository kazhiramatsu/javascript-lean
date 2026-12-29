namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Asi.Tokens × Asi.Call.Script := asiCallSnapshot% "Case0.body"
def report : Asi.Call.Report := EXPECT_ASI_REPORT

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : Asi.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : Asi.Call.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem measured : Asi.Call.matchesReport proposal.2 report = true := by kernel_rfl
theorem proved : ∀ strict, Asi.Call.Reported report strict (script strict raw) :=
  Asi.Call.reports bind comment lex parse measured

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
