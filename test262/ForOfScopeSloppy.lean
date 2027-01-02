namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ForOf.Tokens × ForOf.Lexical.Program :=
  forOfScopeSloppy% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ForOf.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ForOf.Lexical.read .sloppy proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ForOf.Lexical.check proposal.2 = true := by kernel_rfl
theorem proved : ForOf.Lexical.Pass .sloppy false (script false raw) :=
  ForOf.Lexical.pass_sloppy bind comment lex parse evaluated

theorem composed : ForOfScopeComposition.Pass .sloppy false (script false raw) :=
  ForOfScopeComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
