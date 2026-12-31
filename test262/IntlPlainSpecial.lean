namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IntlPlainSpecial.Tokens × IntlPlainSpecial.Program :=
  intlPlainSpecialSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IntlPlainSpecial.lexAll body = .ok proposal.1 :=
  intlPlainSpecialLex% "Case0.body"
theorem parse : IntlPlainSpecial.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : IntlPlainSpecial.verify proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, IntlPlainSpecial.Pass strict (script strict raw) :=
  IntlPlainSpecial.passBoth bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
