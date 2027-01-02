namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TypedSliceDetach.Tokens × TypedSliceDetach.Program :=
  typedSliceDetachSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TypedSliceDetach.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TypedSliceDetach.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TypedSliceDetach.verify proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TypedSliceDetach.Pass strict (script strict raw) :=
  TypedSliceDetach.passBoth bind comment lex parse evaluated

theorem composed : ∀ strict, TypedSliceDetachComposition.Pass strict (script strict raw) :=
  fun mode => TypedSliceDetachComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
