namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × IteratorProposalCounts.Program := iteratorProposalCountsSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorProposalCounts.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorProposalCounts.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : IteratorProposalCounts.check proposal.2 = true := by kernel_rfl
theorem diagnostic : ∀ strict, IteratorProposalCounts.Diagnostic strict (script strict raw) :=
  IteratorProposalCounts.diagnostic_both bind comment lex parse accepted

end Case0
#print axioms Case0.diagnostic
#eval echo Case0.raw
