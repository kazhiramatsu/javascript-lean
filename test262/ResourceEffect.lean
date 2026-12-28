namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ResourceEffect.Tokens × ResourceEffect.Program := resourceEffectSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ResourceEffect.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ResourceEffect.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ResourceEffect.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ResourceEffect.Pass strict (script strict raw) :=
  ResourceEffect.pass bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
