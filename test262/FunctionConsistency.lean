namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × FunctionConsistency.Program := functionConsistencySnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : FunctionConsistency.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : FunctionConsistency.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : FunctionConsistency.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, FunctionConsistency.Pass strict (script strict raw) :=
  FunctionConsistency.pass bind comment lex parse accepted

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
