namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TypedSpeciesCount.Tokens × TypedSpeciesCount.Program :=
  typedSpeciesCountSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TypedSpeciesCount.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TypedSpeciesCount.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TypedSpeciesCount.verify proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TypedSpeciesCount.Pass strict (script strict raw) :=
  TypedSpeciesCount.passBoth bind comment lex parse evaluated

theorem composed : ∀ strict, TypedSpeciesCountComposition.Pass strict (script strict raw) :=
  fun mode => TypedSpeciesCountComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
