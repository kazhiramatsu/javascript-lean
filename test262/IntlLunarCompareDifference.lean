namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IntlLunarCompare.Tokens × IntlLunarCompare.Program :=
  intlLunarCompareSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IntlLunarCompare.lexAll body = .ok proposal.1 :=
  intlLunarCompareLex% "Case0.body"
theorem parse : IntlLunarCompare.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : IntlLunarCompare.verify true proposal.2 = true := by kernel_rfl
theorem diagnostic : ∀ strict, IntlLunarCompare.Pass true strict (script strict raw) :=
  IntlLunarCompare.passBoth bind comment lex parse evaluated

end Case0
#print axioms Case0.diagnostic
#eval echo Case0.raw
