namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × IteratorProposalSurface.Program := iteratorProposalSurfaceSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorProposalSurface.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorProposalSurface.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : IteratorProposalSurface.check proposal.2 = true := by kernel_rfl
theorem diagnostic : ∀ strict, IteratorProposalSurface.Diagnostic strict (script strict raw) :=
  IteratorProposalSurface.diagnostic_both bind comment lex parse accepted

end Case0
#print axioms Case0.diagnostic
#eval echo Case0.raw
