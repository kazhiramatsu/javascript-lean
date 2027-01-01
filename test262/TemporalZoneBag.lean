namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TemporalZoneBag.Tokens × TemporalZoneBag.Program := temporalZoneBagSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TemporalZoneBag.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TemporalZoneBag.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TemporalZoneBag.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TemporalZoneBag.Certified strict (script strict raw) :=
  TemporalZoneBag.prove bind comment lex parse evaluated

theorem composed : ∀ strict, TemporalZoneBagComposition.Certified strict (script strict raw) :=
  fun mode => TemporalZoneBagComposition.certified_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
