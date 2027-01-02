namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × AnnexProperty.Program :=
  annexProperty% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AnnexProperty.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : AnnexProperty.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AnnexProperty.check proposal.2 = true := by kernel_rfl
theorem proved : AnnexProperty.Pass false (script false raw) :=
  AnnexProperty.pass_sloppy bind comment lex parse evaluated

theorem composed : AnnexPropertyComposition.Pass false (script false raw) :=
  AnnexPropertyComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
