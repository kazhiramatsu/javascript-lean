namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TypedSetPrimitive.Tokens × TypedSetPrimitive.Program :=
  typedSetPrimitiveSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TypedSetPrimitive.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TypedSetPrimitive.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TypedSetPrimitive.verify proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TypedSetPrimitive.Pass strict (script strict raw) :=
  TypedSetPrimitive.passBoth bind comment lex parse evaluated

theorem composed : ∀ strict, TypedSetPrimitiveComposition.Pass strict (script strict raw) :=
  fun mode => TypedSetPrimitiveComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
