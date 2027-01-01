namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TypedCallbackPredicate.Tokens × TypedCallbackPredicate.Program :=
  typedCallbackPredicateSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TypedCallbackPredicate.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TypedCallbackPredicate.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TypedCallbackPredicate.verify proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TypedCallbackPredicate.Pass strict (script strict raw) :=
  TypedCallbackPredicate.passBoth bind comment lex parse evaluated

theorem composed : ∀ strict, TypedCallbackPredicateComposition.Pass strict (script strict raw) :=
  fun mode => TypedCallbackPredicateComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
