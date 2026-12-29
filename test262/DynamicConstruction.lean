namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × DynamicConstruction.Program := dynamicConstructionSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : DynamicConstruction.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : DynamicConstruction.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : DynamicConstruction.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, DynamicConstruction.Pass strict (script strict raw) :=
  DynamicConstruction.pass bind comment lex parse accepted

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
