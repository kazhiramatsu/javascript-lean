namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × EvalScopes.Program :=
  evalScopesSloppy% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : EvalScopes.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : EvalScopes.read .sloppy proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : EvalScopes.check proposal.2 = true := by kernel_rfl
theorem proved : EvalScopes.Pass .sloppy false (script false raw) :=
  EvalScopes.pass bind comment lex parse evaluated rfl

theorem composed : EvalScopesComposition.Pass .sloppy false (script false raw) :=
  EvalScopesComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
