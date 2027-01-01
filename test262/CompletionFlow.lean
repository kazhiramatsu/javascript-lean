namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Completions.Tokens × List Completions.Assertion :=
  completionComparisons% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : Completions.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : Completions.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : Completions.both (Completions.Flow.driver false) proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, Completions.Pass (Completions.Flow.driver false) strict (script strict raw) :=
  Completions.pass_both bind comment lex parse evaluated

theorem composed : ∀ strict, CompletionComposition.Pass (Completions.Flow.driver false) strict (script strict raw) :=
  fun mode => CompletionComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
