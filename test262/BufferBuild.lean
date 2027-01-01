namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × BufferBuild.Program :=
  bufferBuild% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : BufferBuild.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : BufferBuild.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : BufferBuild.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, BufferBuild.Pass strict (script strict raw) :=
  BufferBuild.pass_both bind comment lex parse evaluated

theorem composed : ∀ strict, BufferBuildComposition.Pass strict (script strict raw) :=
  fun mode => BufferBuildComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
