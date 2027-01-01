namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TemporalStringPrecision.Tokens × TemporalStringPrecision.Program := temporalStringPrecisionSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TemporalStringPrecision.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TemporalStringPrecision.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TemporalStringPrecision.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TemporalStringPrecision.Certified strict (script strict raw) :=
  TemporalStringPrecision.prove bind comment lex parse evaluated

theorem composed : ∀ strict, TemporalStringPrecisionComposition.Pass strict (script strict raw) :=
  fun mode => TemporalStringPrecisionComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
