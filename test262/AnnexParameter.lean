namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × AnnexParameter.Program :=
  annexParameter% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AnnexParameter.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : AnnexParameter.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AnnexParameter.check proposal.2 = true := by kernel_rfl
theorem proved : AnnexParameter.Pass false (script false raw) :=
  AnnexParameter.pass_sloppy bind comment lex parse evaluated

theorem composed : AnnexParameterComposition.Pass false (script false raw) :=
  AnnexParameterComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
