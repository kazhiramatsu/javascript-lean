namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IteratorZipResult.Tokens × IteratorZipResult.Program :=
  iteratorZipResultSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorZipResult.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorZipResult.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem modes : decide (proposal.2.modes = [IteratorZipResult.short, IteratorZipResult.long,
    IteratorZipResult.strictMode]) = true := by kernel_rfl
theorem shortest : IteratorZipResult.check proposal.2 IteratorZipResult.short = true := by kernel_rfl
theorem longest : IteratorZipResult.check proposal.2 IteratorZipResult.long = true := by kernel_rfl
theorem strictEnd : IteratorZipResult.check proposal.2 IteratorZipResult.strictMode = true := by kernel_rfl
theorem proved : ∀ strict, IteratorZipResult.Pass strict (script strict raw) :=
  IteratorZipResult.passBoth bind comment lex parse modes shortest longest strictEnd

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
