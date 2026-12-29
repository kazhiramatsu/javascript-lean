namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × IteratorProposalSteps.Program := iteratorProposalStepsSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorProposalSteps.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorProposalSteps.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : IteratorProposalSteps.check proposal.2 = true := by kernel_rfl
theorem diagnostic : ∀ strict, IteratorProposalSteps.Diagnostic strict (script strict raw) :=
  IteratorProposalSteps.diagnostic_both bind comment lex parse accepted

end Case0
#print axioms Case0.diagnostic
#eval echo Case0.raw
