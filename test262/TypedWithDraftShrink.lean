namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TypedWithResize.Tokens × TypedWithResize.Program :=
  typedWithDraftShrinkSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TypedWithResize.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TypedWithResize.parse .draft proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TypedWithResize.verify .draft proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TypedWithResize.Pass .draft strict (script strict raw) :=
  TypedWithResize.passBoth bind comment lex parse evaluated

theorem composed : ∀ strict, TypedWithResizeComposition.Pass .draft strict (script strict raw) :=
  fun mode => TypedWithResizeComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
