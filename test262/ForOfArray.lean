namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ForOf.Tokens × ForOf.Sparse.Program :=
  forOfArray% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ForOf.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ForOf.Sparse.read proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ForOf.Sparse.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ForOf.Sparse.Pass strict (script strict raw) :=
  ForOf.Sparse.pass_both bind comment lex parse evaluated

theorem composed : ∀ strict, ForOfArrayComposition.Pass strict (script strict raw) :=
  fun mode => ForOfArrayComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
