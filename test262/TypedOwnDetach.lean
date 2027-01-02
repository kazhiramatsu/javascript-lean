namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TypedOwnDetach.Tokens × TypedOwnDetach.Program :=
  typedOwnDetachSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TypedOwnDetach.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TypedOwnDetach.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TypedOwnDetach.verify proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TypedOwnDetach.Pass strict (script strict raw) :=
  TypedOwnDetach.passBoth bind comment lex parse evaluated

theorem composed : ∀ strict, TypedOwnDetachComposition.Pass strict (script strict raw) :=
  fun mode => TypedOwnDetachComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
