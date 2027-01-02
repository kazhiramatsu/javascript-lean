namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IteratorCopy.Tokens × IteratorCopy.Program :=
  iteratorCopySnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorCopy.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorCopy.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.both = true := by kernel_rfl
theorem proved : ∀ strict, IteratorCopy.Pass strict (script strict raw) :=
  IteratorCopy.passBoth bind comment lex parse evaluated

theorem composed : ∀ strict, IteratorCopyComposition.Pass strict (script strict raw) :=
  fun mode => IteratorCopyComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
