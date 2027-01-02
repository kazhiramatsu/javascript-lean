namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TypedSliceCast.Tokens × TypedSliceCast.Program :=
  typedSliceCastSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TypedSliceCast.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TypedSliceCast.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TypedSliceCast.verify proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TypedSliceCast.Pass strict (script strict raw) :=
  TypedSliceCast.passBoth bind comment lex parse evaluated

theorem composed : ∀ strict, TypedSliceCastComposition.Pass strict (script strict raw) :=
  fun mode => TypedSliceCastComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
