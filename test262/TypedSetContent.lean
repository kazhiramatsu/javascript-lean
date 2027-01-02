namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TypedSetContent.Tokens × TypedSetContent.Program :=
  typedSetContentSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TypedSetContent.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TypedSetContent.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TypedSetContent.verify proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TypedSetContent.Pass strict (script strict raw) :=
  TypedSetContent.passBoth bind comment lex parse evaluated

theorem composed : ∀ strict, TypedSetContentComposition.Pass strict (script strict raw) :=
  fun mode => TypedSetContentComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
