namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IteratorStream.Tokens × IteratorStream.Program :=
  iteratorStreamArraySnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorStream.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorStream.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.helpers = true := by kernel_rfl
theorem proved : ∀ strict, IteratorStream.Pass true strict (script strict raw) :=
  IteratorStream.passBoth (helpers := true) bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
