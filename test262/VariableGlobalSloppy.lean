namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × VariableGlobal.Program :=
  variableGlobalSloppy% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : VariableGlobal.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : VariableGlobal.read .sloppy proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : VariableGlobal.check proposal.2 = true := by kernel_rfl
theorem proved : VariableGlobal.Pass .sloppy false (script false raw) :=
  VariableGlobal.pass_sloppy bind comment lex parse evaluated

theorem composed : VariableGlobalComposition.Pass .sloppy false (script false raw) :=
  VariableGlobalComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
