namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Source.Tokens × TypedArrayConstructors.Program :=
  typedArrayConstructorSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : Arrow.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TypedArrayConstructors.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TypedArrayConstructors.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TypedArrayConstructors.Pass strict (script strict raw) :=
  TypedArrayConstructors.pass bind comment lex parse evaluated

theorem composed : ∀ strict, TypedArrayConstructorComposition.Pass strict (script strict raw) :=
  fun mode => TypedArrayConstructorComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
