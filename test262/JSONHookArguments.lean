namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × JSONHookArguments.Program := jsonHookArgumentsSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : JSONHookArguments.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : JSONHookArguments.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : JSONHookArguments.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, JSONHookArguments.Pass strict (script strict raw) :=
  JSONHookArguments.pass bind comment lex parse accepted

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
