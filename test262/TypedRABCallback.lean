namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TypedRABCallback.Tokens × TypedRABCallback.Program :=
  typedRABCallbackSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TypedRABCallback.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TypedRABCallback.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TypedRABCallback.verify proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TypedRABCallback.Pass strict (script strict raw) :=
  TypedRABCallback.passBoth bind comment lex parse evaluated

theorem composed : ∀ strict, TypedRABCallbackComposition.Pass strict (script strict raw) :=
  fun mode => TypedRABCallbackComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
