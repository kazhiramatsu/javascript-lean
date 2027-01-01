namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TemporalAccessor.Tokens × TemporalAccessor.Program := temporalAccessorSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TemporalAccessor.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TemporalAccessor.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TemporalAccessor.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TemporalAccessor.Pass strict (script strict raw) :=
  TemporalAccessor.pass bind comment lex parse evaluated

theorem composed : ∀ strict, TemporalAccessorComposition.Pass strict (script strict raw) :=
  fun mode => TemporalAccessorComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
