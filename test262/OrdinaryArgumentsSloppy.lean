namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × CallArguments.Program :=
  ordinaryArgumentsSloppy% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : CallArguments.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : CallArguments.read .sloppy proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : CallArguments.check proposal.2 = true := by kernel_rfl
theorem proved : CallArguments.Pass .sloppy false (script false raw) :=
  CallArguments.pass bind comment lex parse evaluated rfl

theorem composed : CallArgumentsComposition.Pass .sloppy false (script false raw) :=
  CallArgumentsComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
