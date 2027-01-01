namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TemporalNumeric.Tokens × TemporalNumeric.Program := temporalNumericSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TemporalNumeric.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TemporalNumeric.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TemporalNumeric.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TemporalNumeric.Pass strict (script strict raw) :=
  TemporalNumeric.pass bind comment lex parse evaluated

theorem composed : ∀ strict, TemporalNumericComposition.Pass strict (script strict raw) :=
  fun mode => TemporalNumericComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
