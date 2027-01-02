namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TypedRange.Tokens × TypedRange.Program :=
  typedRangeSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TypedRange.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TypedRange.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TypedRange.verify proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TypedRange.Pass strict (script strict raw) :=
  TypedRange.passBoth bind comment lex parse evaluated

theorem composed : ∀ strict, TypedRangeComposition.Pass strict (script strict raw) :=
  fun mode => TypedRangeComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
