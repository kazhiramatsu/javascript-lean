namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × ClassicForCellsEval.Program :=
  classicForCellsEval% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ClassicForCellsEval.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : ClassicForCellsEval.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ClassicForCellsEval.check proposal.2 = true := by kernel_rfl
theorem proved : ClassicForCellsEval.Pass false (script false raw) :=
  ClassicForCellsEval.pass_sloppy bind comment lex parse evaluated

theorem composed : ClassicForCellsEvalComposition.Pass false (script false raw) :=
  ClassicForCellsEvalComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
