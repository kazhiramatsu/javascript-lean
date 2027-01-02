namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × EvalCells.Program :=
  evalCellsSloppy% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : EvalCells.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : EvalCells.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : EvalCells.check proposal.2 = true := by kernel_rfl
theorem proved : EvalCells.Pass false (script false raw) :=
  EvalCells.pass_sloppy bind comment lex parse evaluated

theorem composed : EvalCellsComposition.Pass false (script false raw) :=
  EvalCellsComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
