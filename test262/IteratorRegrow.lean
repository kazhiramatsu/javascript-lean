namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IteratorRegrow.Staged.Certificate body :=
  iteratorRegrowSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem evaluated : proposal.program.both = true := proposal.checked
theorem proved : ∀ strict, IteratorRegrow.Staged.Pass strict (script strict raw) :=
  IteratorRegrow.Staged.passBoth proposal.toSnapshot bind comment evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
