namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TypedCallbackCount.Tokens × TypedCallbackCount.Program :=
  typedCallbackCountSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TypedCallbackCount.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TypedCallbackCount.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TypedCallbackCount.verify proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TypedCallbackCount.Pass strict (script strict raw) :=
  TypedCallbackCount.passBoth bind comment lex parse evaluated

theorem composed : ∀ strict, TypedCallbackCountComposition.Pass strict (script strict raw) :=
  fun mode => TypedCallbackCountComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
