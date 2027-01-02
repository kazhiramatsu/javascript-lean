namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TypedSetSlots.Tokens × TypedSetSlots.Program :=
  typedSetSlotsSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TypedSetSlots.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TypedSetSlots.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TypedSetSlots.verify proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TypedSetSlots.Pass strict (script strict raw) :=
  TypedSetSlots.passBoth bind comment lex parse evaluated

theorem composed : ∀ strict, TypedSetSlotsComposition.Pass strict (script strict raw) :=
  fun mode => TypedSetSlotsComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
