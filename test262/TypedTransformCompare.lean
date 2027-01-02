namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TypedTransform.Tokens × TypedTransform.Program :=
  typedTransformCompareSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TypedTransform.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TypedTransform.parse .compare proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TypedTransform.verify .compare proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TypedTransform.Pass .compare strict (script strict raw) :=
  TypedTransform.passBoth bind comment lex parse evaluated

theorem composed : ∀ strict, TypedTransformComposition.Pass .compare strict (script strict raw) :=
  fun mode => TypedTransformComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
