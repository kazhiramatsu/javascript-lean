namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TemporalFieldCopy.Tokens × TemporalFieldCopy.Program := temporalFieldCopySnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TemporalFieldCopy.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TemporalFieldCopy.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TemporalFieldCopy.check proposal.2 = true := by kernel_rfl
theorem helpers : proposal.2.helper = false := by kernel_rfl
theorem proved : ∀ strict, TemporalFieldCopy.Certified false strict (script strict raw) :=
  TemporalFieldCopy.prove bind comment lex parse evaluated helpers

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
