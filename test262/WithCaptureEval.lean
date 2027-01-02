namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × WithCapture.Program :=
  withCaptureEval% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : WithCapture.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : WithCapture.read .eval proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : WithCapture.check proposal.2 = true := by kernel_rfl
theorem proved : WithCapture.Pass .eval false (script false raw) :=
  WithCapture.pass_sloppy bind comment lex parse evaluated

theorem composed : WithCaptureComposition.Pass .eval false (script false raw) :=
  WithCaptureComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
