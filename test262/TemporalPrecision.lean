namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TemporalPrecision.Tokens × TemporalPrecision.Program := temporalPrecisionSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TemporalPrecision.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TemporalPrecision.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TemporalPrecision.check false proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TemporalPrecision.Certified false strict (script strict raw) :=
  fun strict => TemporalPrecision.certify (TemporalPrecision.pass bind comment lex parse evaluated strict)

theorem composed : ∀ strict, TemporalPrecisionComposition.Certified false strict (script strict raw) :=
  fun mode => TemporalPrecisionComposition.certified_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
