namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ComputedPower.Tokens × ComputedPower.Program :=
  computedPower% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ComputedPower.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : ComputedPower.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ComputedPower.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ComputedPower.Pass strict (script strict raw) :=
  ComputedPower.pass_both bind comment lex parse evaluated

theorem composed : ∀ strict, ComputedPower.PowerFlow.Pass strict (script strict raw) :=
  fun mode => ComputedPower.PowerFlow.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
