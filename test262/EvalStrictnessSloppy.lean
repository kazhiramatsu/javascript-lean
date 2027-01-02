namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × EvalStrictness.Program :=
  evalStrictnessSloppy% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : EvalStrictness.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : EvalStrictness.read .sloppy proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : EvalStrictness.check proposal.2 = true := by kernel_rfl
theorem proved : EvalStrictness.Pass .sloppy false (script false raw) :=
  EvalStrictness.pass bind comment lex parse evaluated rfl

theorem composed : EvalStrictnessComposition.Pass .sloppy false (script false raw) :=
  EvalStrictnessComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
