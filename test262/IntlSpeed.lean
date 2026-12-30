namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IntlSpeed.Tokens × IntlSpeed.Program :=
  intlSpeedSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IntlSpeed.lexAll body = .ok proposal.1 :=
  intlSpeedLex% "Case0.body"
theorem parse : IntlSpeed.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : IntlSpeed.verify .string proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, IntlSpeed.Pass .string strict (script strict raw) :=
  IntlSpeed.passBoth bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
