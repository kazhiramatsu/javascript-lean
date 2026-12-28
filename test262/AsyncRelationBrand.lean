namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : RelationBrand.Tokens × AsyncRelationBrand.Program :=
  asyncRelationBrand% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncRelationBrand.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncRelationBrand.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AsyncRelationBrand.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, AsyncRelationBrand.Pass strict (script strict raw) :=
  AsyncRelationBrand.pass_both bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
