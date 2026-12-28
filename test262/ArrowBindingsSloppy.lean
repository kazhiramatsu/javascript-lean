namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × ArrowBindings.Program :=
  arrowBindingsSloppy% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ArrowBindings.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : ArrowBindings.read .sloppy proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ArrowBindings.check proposal.2 = true := by kernel_rfl
theorem proved : ArrowBindings.Pass .sloppy false (script false raw) :=
  ArrowBindings.pass bind comment lex parse evaluated rfl

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
