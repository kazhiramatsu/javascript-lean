namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IntlLegacy.Tokens × IntlLegacy.Program :=
  intlLegacySnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IntlLegacy.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IntlLegacy.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : IntlLegacy.verify proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, IntlLegacy.Pass strict (script strict raw) :=
  IntlLegacy.passBoth bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
