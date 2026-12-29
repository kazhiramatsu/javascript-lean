namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × GlobalBagFailure.Program := globalBagFailureSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : GlobalBagFailure.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : GlobalBagFailure.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : GlobalBagFailure.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, GlobalBagFailure.Pass strict (script strict raw) :=
  GlobalBagFailure.pass bind comment lex parse accepted

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
