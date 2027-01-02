namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × ClassicForDeep.Program :=
  classicForDeepSloppy% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ClassicForLabel.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : ClassicForDeep.read .sloppy proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ClassicForDeep.check proposal.2 = true := by kernel_rfl
theorem proved : ClassicForDeep.Pass .sloppy false (script false raw) :=
  ClassicForDeep.pass_sloppy bind comment lex parse evaluated

theorem composed : ClassicForDeepComposition.Pass .sloppy false (script false raw) :=
  ClassicForDeepComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
