namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IntlHourCycle.Tokens × IntlHourCycle.Program :=
  intlHourCycleSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IntlHourCycle.lexAll body = .ok proposal.1 :=
  intlHourCycleLex% "Case0.body"
theorem parse : IntlHourCycle.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : IntlHourCycle.verify .defaultData proposal.2 = true := by kernel_rfl
theorem diagnostic : ∀ strict, IntlHourCycle.Pass .defaultData strict (script strict raw) :=
  IntlHourCycle.passBoth bind comment lex parse evaluated

end Case0
#print axioms Case0.diagnostic
#eval echo Case0.raw
