namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TemporalBagEvents.Tokens × TemporalBagEvents.Program := temporalBagEventsSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TemporalBagEvents.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TemporalBagEvents.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TemporalBagEvents.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TemporalBagEvents.Certified strict (script strict raw) :=
  TemporalBagEvents.prove bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
