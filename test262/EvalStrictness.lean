namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × EvalStrictness.Program :=
  evalStrictness% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : EvalStrictness.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : EvalStrictness.read .both proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : EvalStrictness.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, EvalStrictness.Pass .both strict (script strict raw) :=
  EvalStrictness.pass_both bind comment lex parse evaluated

theorem composed : ∀ strict, EvalStrictnessComposition.Pass .both strict (script strict raw) :=
  fun mode => EvalStrictnessComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
