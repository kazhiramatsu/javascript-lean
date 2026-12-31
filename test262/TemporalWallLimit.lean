namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TemporalWallLimit.Tokens × TemporalWallLimit.Program := temporalWallLimitSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TemporalWallLimit.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TemporalWallLimit.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TemporalWallLimit.check proposal.2 = true := by kernel_rfl
theorem diagnostic : ∀ strict, TemporalWallLimit.Diagnostic strict (script strict raw) :=
  TemporalWallLimit.prove bind comment lex parse evaluated

end Case0
#print axioms Case0.diagnostic
#eval echo Case0.raw
