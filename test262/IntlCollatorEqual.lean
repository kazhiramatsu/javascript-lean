namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IntlCollatorEqual.Tokens × IntlCollatorEqual.Program :=
  intlCollatorEqualSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IntlCollatorEqual.lexAll body = .ok proposal.1 :=
  intlCollatorEqualLex% "Case0.body"
theorem parse : IntlCollatorEqual.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : IntlCollatorEqual.verify proposal.2 = true :=
  intlCollatorEqualRows% "Case0.body"
theorem proved : ∀ strict, IntlCollatorEqual.Pass strict (script strict raw) :=
  IntlCollatorEqual.passBoth bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
