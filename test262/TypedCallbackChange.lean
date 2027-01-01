namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TypedCallbackChange.Tokens × TypedCallbackChange.Program :=
  typedCallbackChangeSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TypedCallbackChange.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TypedCallbackChange.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TypedCallbackChange.verify proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TypedCallbackChange.Pass strict (script strict raw) :=
  TypedCallbackChange.passBoth bind comment lex parse evaluated

theorem composed : ∀ strict, TypedCallbackChangeComposition.Pass strict (script strict raw) :=
  fun mode => TypedCallbackChangeComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
