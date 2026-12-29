namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × IteratorProposalFirst.Program := iteratorProposalFirstSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorProposalFirst.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorProposalFirst.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : IteratorProposalFirst.check proposal.2 = true := by kernel_rfl
theorem diagnostic : ∀ strict, IteratorProposalFirst.Diagnostic strict (script strict raw) :=
  IteratorProposalFirst.diagnostic_both bind comment lex parse accepted

end Case0
#print axioms Case0.diagnostic
#eval echo Case0.raw
