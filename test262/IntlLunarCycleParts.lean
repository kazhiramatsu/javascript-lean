namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IntlLunarCycle.Tokens × IntlLunarCycle.Program :=
  intlLunarCycleSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IntlLunarCycle.lexAll body = .ok proposal.1 :=
  intlLunarCycleLex% "Case0.body"
theorem parse : IntlLunarCycle.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : IntlLunarCycle.verify .components proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, IntlLunarCycle.Pass .components strict (script strict raw) :=
  IntlLunarCycle.passBoth bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
