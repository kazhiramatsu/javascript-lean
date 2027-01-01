namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TemporalGetter.Tokens × TemporalGetter.Program := temporalGetterSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TemporalGetter.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TemporalGetter.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TemporalGetter.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TemporalGetter.Pass strict (script strict raw) :=
  TemporalGetter.pass bind comment lex parse evaluated

theorem composed : ∀ strict, TemporalGetterComposition.Pass strict (script strict raw) :=
  fun mode => TemporalGetterComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
