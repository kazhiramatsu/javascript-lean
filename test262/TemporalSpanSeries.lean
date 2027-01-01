namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TemporalSpanSeries.Tokens × TemporalSpanSeries.Program := temporalSpanSeriesSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TemporalSpanSeries.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TemporalSpanSeries.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TemporalSpanSeries.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TemporalSpanSeries.Certified strict (script strict raw) :=
  TemporalSpanSeries.prove bind comment lex parse evaluated

theorem composed : ∀ strict, TemporalSpanSeriesComposition.Certified strict (script strict raw) :=
  fun mode => TemporalSpanSeriesComposition.certified_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
