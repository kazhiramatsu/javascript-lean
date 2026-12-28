namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ResourceEffectMove.Tokens × ResourceEffectMove.Program := resourceEffectMoveSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ResourceEffectMove.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ResourceEffectMove.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ResourceEffectMove.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ResourceEffectMove.Pass strict (script strict raw) :=
  ResourceEffectMove.pass bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
