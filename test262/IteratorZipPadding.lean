namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IteratorZipPadding.Tokens × IteratorZipPadding.Program :=
  iteratorZipPaddingSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorZipPadding.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorZipPadding.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem first : IteratorZipPadding.before proposal.2.body = true := by kernel_rfl
theorem batch : IteratorZipPadding.Batch proposal.2 (IteratorZipPadding.schedule proposal.2) :=
  iteratorZipPaddingBatch% "Case0.body"
theorem proved : ∀ strict, IteratorZipPadding.Pass strict (script strict raw) :=
  IteratorZipPadding.passBoth bind comment lex parse first batch

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
