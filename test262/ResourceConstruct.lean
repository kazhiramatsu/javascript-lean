namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ResourceConstruct.Tokens × ResourceConstruct.Program := resourceConstructSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ResourceConstruct.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ResourceConstruct.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ResourceConstruct.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ResourceConstruct.Pass strict (script strict raw) :=
  ResourceConstruct.pass bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
