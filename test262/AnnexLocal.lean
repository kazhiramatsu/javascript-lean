namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × AnnexLocal.Program :=
  annexLocal% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AnnexLocal.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : AnnexLocal.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AnnexLocal.Contrast.ordinary proposal.2 = true := by kernel_rfl
theorem proved : AnnexLocal.Pass false false (script false raw) :=
  AnnexLocal.Contrast.ordinary_sloppy bind comment lex parse evaluated

theorem composed : AnnexLocalComposition.Pass false false (script false raw) :=
  AnnexLocalComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
