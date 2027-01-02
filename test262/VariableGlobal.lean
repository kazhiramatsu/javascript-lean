namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × VariableGlobal.Program :=
  variableGlobal% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : VariableGlobal.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : VariableGlobal.read .both proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : VariableGlobal.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, VariableGlobal.Pass .both strict (script strict raw) :=
  VariableGlobal.pass_both bind comment lex parse evaluated

theorem composed : ∀ strict, VariableGlobalComposition.Pass .both strict (script strict raw) :=
  fun mode => VariableGlobalComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
