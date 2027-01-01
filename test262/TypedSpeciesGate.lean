namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TypedSpeciesGate.Tokens × TypedSpeciesGate.Program :=
  typedSpeciesGateSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TypedSpeciesGate.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TypedSpeciesGate.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TypedSpeciesGate.verify proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TypedSpeciesGate.Pass strict (script strict raw) :=
  TypedSpeciesGate.passBoth bind comment lex parse evaluated

theorem composed : ∀ strict, TypedSpeciesGateComposition.Pass strict (script strict raw) :=
  fun mode => TypedSpeciesGateComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
