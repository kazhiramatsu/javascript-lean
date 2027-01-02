namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ArrayHas.Tokens × ArrayHas.Program :=
  arrayHasSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ArrayHas.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ArrayHas.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ArrayHas.verify true proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ArrayHas.Pass true strict (script strict raw) :=
  ArrayHas.passBoth bind comment lex parse evaluated

theorem composed : ∀ strict, ArrayHasComposition.Pass true strict (script strict raw) :=
  fun mode => ArrayHasComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
