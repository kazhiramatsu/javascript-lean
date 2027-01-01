namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Defaults.Tokens × Defaults.Program :=
  defaultsSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : Defaults.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : Defaults.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : proposal.2.check = true := by kernel_rfl
theorem proved : ∀ strict, Defaults.Pass strict (script strict raw) :=
  Defaults.pass bind comment lex parse evaluated

theorem composed : ∀ strict, Defaults.ParameterFlow.Pass strict (script strict raw) :=
  fun mode => Defaults.ParameterFlow.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
