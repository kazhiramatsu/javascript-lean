namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ArraySortPair.Tokens × ArraySortPair.Program :=
  arraySortPairSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ArraySortPair.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ArraySortPair.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ArraySortPair.verify true proposal.2 = true := by kernel_rfl
theorem diagnostic : ∀ strict, ArraySortPair.Pass true strict (script strict raw) :=
  ArraySortPair.passBoth bind comment lex parse evaluated

end Case0
#print axioms Case0.diagnostic
#eval echo Case0.raw
