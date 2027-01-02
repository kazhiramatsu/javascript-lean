namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TypedSortGate.Tokens × TypedSortGate.Program :=
  typedSortGateSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TypedSortGate.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TypedSortGate.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TypedSortGate.verify proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TypedSortGate.Pass strict (script strict raw) :=
  TypedSortGate.passBoth bind comment lex parse evaluated

theorem composed : ∀ strict, TypedSortGateComposition.Pass strict (script strict raw) :=
  fun mode => TypedSortGateComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
