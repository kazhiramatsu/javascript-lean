namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × VariableHoist.Program :=
  variableHoistEval% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncFromSync.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : VariableHoist.read .sloppy proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : VariableHoist.check proposal.2 = true := by kernel_rfl
theorem proved : VariableHoist.Pass .sloppy false (script false raw) :=
  VariableHoist.pass_sloppy bind comment lex parse evaluated

theorem composed : VariableHoistComposition.Pass .sloppy false (script false raw) :=
  VariableHoistComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
