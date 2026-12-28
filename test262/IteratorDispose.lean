namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IteratorProps.Tokens × IteratorProps.Program :=
  iteratorDisposeSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorProps.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorProps.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.disposal = true := by kernel_rfl
theorem proved : ∀ strict, IteratorProps.Pass true false strict (script strict raw) :=
  IteratorProps.passBoth (draft := true) (helpers := false) bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
