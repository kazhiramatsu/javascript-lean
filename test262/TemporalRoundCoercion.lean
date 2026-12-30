namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TemporalRoundCoercion.Tokens × TemporalRoundCoercion.Program := temporalRoundCoercionSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TemporalRoundCoercion.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TemporalRoundCoercion.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TemporalRoundCoercion.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TemporalRoundCoercion.Certified strict (script strict raw) :=
  TemporalRoundCoercion.prove bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
