namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TypedWindowGate.Tokens × TypedWindowGate.Program :=
  typedWindowGateSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TypedWindowGate.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TypedWindowGate.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TypedWindowGate.verify proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TypedWindowGate.Pass strict (script strict raw) :=
  TypedWindowGate.passBoth bind comment lex parse evaluated

theorem composed : ∀ strict, TypedWindowGateComposition.Pass strict (script strict raw) :=
  fun mode => TypedWindowGateComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
