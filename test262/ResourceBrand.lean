namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ResourceBrand.Tokens × ResourceBrand.Program := resourceBrandSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ResourceBrand.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ResourceBrand.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ResourceBrand.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ResourceBrand.Pass strict (script strict raw) :=
  ResourceBrand.pass bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
