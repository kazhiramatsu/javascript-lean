namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × AnnexBarrier.Program :=
  annexBarrier% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AnnexBarrier.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : AnnexBarrier.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AnnexBarrier.check proposal.2 = true := by kernel_rfl
theorem proved : AnnexBarrier.Pass false (script false raw) :=
  AnnexBarrier.pass_sloppy bind comment lex parse evaluated

theorem composed : AnnexBarrierComposition.Pass false (script false raw) :=
  AnnexBarrierComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
