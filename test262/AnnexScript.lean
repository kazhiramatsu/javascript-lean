namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × AnnexScript.Program :=
  annexScript% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AnnexScript.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : AnnexScript.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AnnexScript.checkKind false proposal.2 = true := by kernel_rfl
theorem proved : AnnexScript.Pass false false (script false raw) :=
  AnnexScript.pass_sloppy bind comment lex parse evaluated

theorem composed : AnnexScriptComposition.Pass false false (script false raw) :=
  AnnexScriptComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
