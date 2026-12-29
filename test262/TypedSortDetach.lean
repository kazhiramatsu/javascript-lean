namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TypedSortDetach.Tokens × TypedSortDetach.Program :=
  typedSortDetachSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TypedSortDetach.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TypedSortDetach.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TypedSortDetach.verify proposal.2 = true := by kernel_rfl
theorem diagnostic : ∀ strict, TypedSortDetach.Pass strict (script strict raw) :=
  TypedSortDetach.passBoth bind comment lex parse evaluated

end Case0
#print axioms Case0.diagnostic
#eval echo Case0.raw
