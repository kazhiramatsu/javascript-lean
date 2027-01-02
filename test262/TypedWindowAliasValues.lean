namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TypedWindowAlias.Tokens × TypedWindowAlias.Program :=
  typedWindowAliasValuesSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TypedWindowAlias.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : TypedWindowAlias.parse .values proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TypedWindowAlias.verify .values proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TypedWindowAlias.Pass .values strict (script strict raw) :=
  TypedWindowAlias.passBoth bind comment lex parse evaluated

theorem composed : ∀ strict, TypedWindowAliasComposition.Pass .values strict (script strict raw) :=
  fun mode => TypedWindowAliasComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
