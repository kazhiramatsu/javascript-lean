namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ComputedReserved.Tokens × ComputedReserved.Program :=
  computedReserved% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ComputedReserved.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : ComputedReserved.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ComputedReserved.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ComputedReserved.Pass strict (script strict raw) :=
  ComputedReserved.pass_both bind comment lex parse evaluated

theorem composed : ∀ strict, ComputedReserved.ReservedFlow.Pass strict (script strict raw) :=
  fun mode => ComputedReserved.ReservedFlow.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
