namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IteratorBuild.Tokens × IteratorBuild.Program :=
  iteratorBuildPropertiesSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IteratorBuild.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IteratorBuild.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.helpers = true := by kernel_rfl
theorem proved : ∀ strict, IteratorBuild.Pass true strict (script strict raw) :=
  IteratorBuild.passBoth (helpers := true) bind comment lex parse evaluated

theorem composed : ∀ strict, IteratorBuildComposition.Pass true strict (script strict raw) :=
  fun mode => IteratorBuildComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
