namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : StringUnits.Tokens × StringUnits.Program :=
  stringUnits% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : StringUnits.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : StringUnits.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : StringUnits.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, StringUnits.Pass strict (script strict raw) :=
  StringUnits.pass_both bind comment lex parse evaluated

theorem composed : ∀ strict, StringUnits.UnitFlow.Pass strict (script strict raw) :=
  fun mode => StringUnits.UnitFlow.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
