namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IntlIterable.Tokens × IntlIterable.Program :=
  intlIterableSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IntlIterable.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IntlIterable.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : IntlIterable.verify false proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, IntlIterable.Pass false strict (script strict raw) :=
  IntlIterable.passBoth bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
