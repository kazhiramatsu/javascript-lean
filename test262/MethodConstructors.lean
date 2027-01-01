namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : MethodConstructors.Tokens × MethodConstructors.Program := methodConstructorsSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : MethodConstructors.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : MethodConstructors.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : MethodConstructors.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, MethodConstructors.Pass strict (script strict raw) :=
  MethodConstructors.pass bind comment lex parse accepted

theorem composed : ∀ strict, MethodConstructorComposition.Pass strict (script strict raw) :=
  fun mode => MethodConstructorComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
