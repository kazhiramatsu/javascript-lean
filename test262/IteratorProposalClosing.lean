namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × IteratorProposalClosing.Program := iteratorProposalClosingSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorProposalClosing.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorProposalClosing.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : IteratorProposalClosing.check proposal.2 = true := by kernel_rfl
theorem diagnostic : ∀ strict, IteratorProposalClosing.Diagnostic strict (script strict raw) :=
  IteratorProposalClosing.diagnostic_both bind comment lex parse accepted

end Case0
#print axioms Case0.diagnostic
#eval echo Case0.raw
