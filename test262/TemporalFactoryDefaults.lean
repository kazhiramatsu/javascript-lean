namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TemporalFactoryDefaults.Tokens × TemporalFactoryDefaults.Program := temporalFactoryDefaultsSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TemporalFactoryDefaults.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TemporalFactoryDefaults.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem uses : proposal.2.helper = false := by kernel_rfl
theorem evaluated : TemporalFactoryDefaults.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TemporalFactoryDefaults.Certified false strict (script strict raw) :=
  TemporalFactoryDefaults.prove bind comment lex parse uses evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
