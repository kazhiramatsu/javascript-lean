namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TemporalReplica.Tokens × TemporalReplica.Program := temporalReplicaSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TemporalReplica.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TemporalReplica.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem uses : proposal.2.expect.usesHelper = false := by kernel_rfl
theorem evaluated : TemporalReplica.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TemporalReplica.Certified false strict (script strict raw) :=
  TemporalReplica.prove bind comment lex parse uses evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
