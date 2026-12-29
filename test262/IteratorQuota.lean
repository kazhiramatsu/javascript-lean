namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × IteratorQuota.Program := iteratorQuotaSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorQuota.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorQuota.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : IteratorQuota.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, IteratorQuota.Pass strict (script strict raw) :=
  IteratorQuota.pass bind comment lex parse accepted

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
