namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TemporalMonthBound.Tokens × TemporalMonthBound.Program := temporalMonthBoundSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TemporalMonthBound.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TemporalMonthBound.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TemporalMonthBound.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TemporalMonthBound.Certified strict (script strict raw) :=
  TemporalMonthBound.prove bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
