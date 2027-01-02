namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × AggregateFields.Program :=
  aggregateFields% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AggregateFields.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : AggregateFields.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AggregateFields.approved false proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, AggregateFields.Pass false strict (script strict raw) :=
  AggregateFields.verified bind comment lex parse evaluated

theorem composed : ∀ strict, AggregateFieldsComposition.Pass false strict (script strict raw) :=
  fun mode => AggregateFieldsComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
