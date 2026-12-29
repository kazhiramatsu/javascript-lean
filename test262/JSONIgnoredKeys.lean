namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × JSONIgnoredKeys.Program := jsonIgnoredKeysSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : JSONIgnoredKeys.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : JSONIgnoredKeys.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : JSONIgnoredKeys.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, JSONIgnoredKeys.Pass strict (script strict raw) :=
  JSONIgnoredKeys.pass bind comment lex parse accepted

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
