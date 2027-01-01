namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : AsyncPromiseCapability.Tokens × AsyncPromiseCapability.File := asyncPromiseCapabilitySnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncPromiseCapability.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncPromiseCapability.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check = true := by kernel_rfl
theorem proved : ∀ strict, AsyncPromiseCapability.Pass strict (script strict raw) :=
  AsyncPromiseCapability.pass bind comment lex parse evaluated

theorem composed : ∀ strict, AsyncPromiseCapabilityComposition.Pass strict (script strict raw) :=
  fun mode => AsyncPromiseCapabilityComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
