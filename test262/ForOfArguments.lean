namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ForOf.Tokens × ForOf.Arguments.Program :=
  forOfArguments% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ForOf.Arguments.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : ForOf.Arguments.read proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ForOf.Arguments.check proposal.2 = true := by kernel_rfl
theorem proved : ForOf.Arguments.Pass (script false raw) :=
  ForOf.Arguments.pass bind comment lex parse evaluated

theorem composed : ForOfArgumentsComposition.Pass (script false raw) :=
  ForOfArgumentsComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
