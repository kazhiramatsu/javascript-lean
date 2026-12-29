namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × JSONReplacerAppend.Program := jsonReplacerAppendSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : JSONReplacerAppend.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : JSONReplacerAppend.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : JSONReplacerAppend.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, JSONReplacerAppend.Pass strict (script strict raw) :=
  JSONReplacerAppend.pass bind comment lex parse accepted

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
