namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def hint : (JsProof.Test262.Runtime.Tokens × IteratorProposalArrays.Program) × List IteratorProposalArrays.Slices.Mark :=
  iteratorProposalArraysSnapshot% "Case0.body"
def proposal := hint.1
def marks := hint.2

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorProposalArrays.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorProposalArrays.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem setup : IteratorProposalArrays.declarations IteratorProposalArrays.initial proposal.2.declarations =
    some (IteratorProposalArrays.Slices.point marks 0) := by kernel_rfl
theorem cut0 : IteratorProposalArrays.Slices.Part proposal.2 marks 0 := by
  unfold IteratorProposalArrays.Slices.Part
  kernel_rfl
theorem cut1 : IteratorProposalArrays.Slices.Part proposal.2 marks 1 := by
  unfold IteratorProposalArrays.Slices.Part
  kernel_rfl
theorem cut2 : IteratorProposalArrays.Slices.Part proposal.2 marks 2 := by
  unfold IteratorProposalArrays.Slices.Part
  kernel_rfl
theorem cut3 : IteratorProposalArrays.Slices.Part proposal.2 marks 3 := by
  unfold IteratorProposalArrays.Slices.Part
  kernel_rfl
theorem cut4 : IteratorProposalArrays.Slices.Part proposal.2 marks 4 := by
  unfold IteratorProposalArrays.Slices.Part
  kernel_rfl
theorem cut5 : IteratorProposalArrays.Slices.Part proposal.2 marks 5 := by
  unfold IteratorProposalArrays.Slices.Part
  kernel_rfl
theorem cut6 : IteratorProposalArrays.Slices.Part proposal.2 marks 6 := by
  unfold IteratorProposalArrays.Slices.Part
  kernel_rfl
theorem cut7 : IteratorProposalArrays.Slices.Part proposal.2 marks 7 := by
  unfold IteratorProposalArrays.Slices.Part
  kernel_rfl
theorem complete : IteratorProposalArrays.Slices.pending proposal.2 8 = [] := by kernel_rfl

theorem accepted : IteratorProposalArrays.check proposal.2 = true :=
  IteratorProposalArrays.Slices.checked marks setup cut0 cut1 cut2 cut3 cut4 cut5 cut6 cut7 complete
theorem diagnostic : ∀ strict, IteratorProposalArrays.Diagnostic strict (script strict raw) :=
  IteratorProposalArrays.diagnostic_both bind comment lex parse accepted

end Case0
#print axioms Case0.diagnostic
#eval echo Case0.raw
