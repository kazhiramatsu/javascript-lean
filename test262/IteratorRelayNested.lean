namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × IteratorRelay.Program := iteratorRelaySnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorRelay.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorRelay.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem profile : IteratorRelay.usesCompare proposal.2 = false := by kernel_rfl
theorem accepted : IteratorRelay.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, IteratorRelay.Pass false strict (script strict raw) :=
  IteratorRelay.pass bind comment lex parse profile accepted

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
