namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ResourceNewTarget.Tokens × ResourceNewTarget.Program := resourceNewTargetSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ResourceNewTarget.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ResourceNewTarget.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ResourceNewTarget.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ResourceNewTarget.Pass strict (script strict raw) :=
  ResourceNewTarget.pass bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
