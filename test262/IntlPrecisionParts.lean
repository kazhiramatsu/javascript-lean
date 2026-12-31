namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IntlPrecisionParts.Tokens × IntlPrecisionParts.Program :=
  intlPrecisionPartsSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IntlPrecisionParts.lexAll body = .ok proposal.1 :=
  intlPrecisionPartsLex% "Case0.body"
theorem parse : IntlPrecisionParts.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : IntlPrecisionParts.verify false proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, IntlPrecisionParts.Pass false strict (script strict raw) :=
  IntlPrecisionParts.passBoth bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
