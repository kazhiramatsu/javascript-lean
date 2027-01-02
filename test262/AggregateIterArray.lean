namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × AggregateIter.Program :=
  aggregateIter% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AggregateIter.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : AggregateIter.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AggregateIter.approved AggregateIter.Mode.array proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, AggregateIter.Pass AggregateIter.Mode.array strict (script strict raw) :=
  AggregateIter.verified bind comment lex parse evaluated

theorem composed : ∀ strict, AggregateIterComposition.Pass AggregateIter.Mode.array strict (script strict raw) :=
  fun mode => AggregateIterComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
