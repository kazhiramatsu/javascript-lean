namespace Case0

def header := include_str "Case0.header"
def proposal : AggregateIter.ScriptTree := aggregateIterCases% "Case0.body"
def body := proposal.body
def raw := header ++ body

theorem bind : raw = header ++ body := rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem evaluated : AggregateIter.approved .failures (.failures proposal.statements) = true := by kernel_rfl
theorem proved : ∀ strict, AggregateIter.FailurePass strict (script strict raw) :=
  AggregateIter.failures proposal bind comment evaluated

theorem composed : ∀ strict, AggregateIterComposition.FailurePass strict (script strict raw) :=
  fun strict => AggregateIterComposition.failure_pass_iff.mpr (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
