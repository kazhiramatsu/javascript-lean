namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × JSONDirect.Program := jsonDirectSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : JSONDirect.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : JSONDirect.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : JSONDirect.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, JSONDirect.Pass strict (script strict raw) :=
  JSONDirect.pass bind comment lex parse accepted

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
