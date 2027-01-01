namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TemporalCalendarInput.Tokens × TemporalCalendarInput.Program := temporalCalendarInputSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TemporalCalendarInput.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TemporalCalendarInput.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TemporalCalendarInput.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TemporalCalendarInput.Certified strict (script strict raw) :=
  TemporalCalendarInput.prove bind comment lex parse evaluated

theorem composed : ∀ strict, TemporalCalendarInputComposition.Certified strict (script strict raw) :=
  fun mode => TemporalCalendarInputComposition.certified_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
