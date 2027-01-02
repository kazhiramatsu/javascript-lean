namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TypedFilterCut.Tokens × TypedFilterCut.Program :=
  typedFilterDraftShrinkSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TypedFilterCut.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TypedFilterCut.parse .draftShrink proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TypedFilterCut.verify .draftShrink proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TypedFilterCut.Pass .draftShrink strict (script strict raw) :=
  TypedFilterCut.passBoth bind comment lex parse evaluated

theorem composed : ∀ strict, TypedFilterCutComposition.Pass .draftShrink strict (script strict raw) :=
  fun mode => TypedFilterCutComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
