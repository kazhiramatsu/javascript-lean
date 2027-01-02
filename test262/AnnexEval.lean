namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × AnnexEval.Program :=
  annexEval% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AnnexEval.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : AnnexEval.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AnnexEval.check proposal.2 = true := by kernel_rfl
theorem proved : AnnexEval.Pass false (script false raw) :=
  AnnexEval.pass_sloppy bind comment lex parse evaluated

theorem composed : AnnexEvalComposition.Pass false (script false raw) :=
  AnnexEvalComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
