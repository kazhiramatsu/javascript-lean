namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TypedSetRetry.Tokens × TypedSetRetry.Program :=
  typedSetRetrySnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TypedSetRetry.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TypedSetRetry.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TypedSetRetry.verify proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TypedSetRetry.Pass strict (script strict raw) :=
  TypedSetRetry.passBoth bind comment lex parse evaluated

theorem composed : ∀ strict, TypedSetRetryComposition.Pass strict (script strict raw) :=
  fun mode => TypedSetRetryComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
