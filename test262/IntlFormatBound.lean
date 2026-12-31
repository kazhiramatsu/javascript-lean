namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IntlFormat.Tokens × IntlFormat.Program :=
  intlFormatSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IntlFormat.lexAll body = .ok proposal.1 :=
  intlFormatLex% "Case0.body"
theorem parse : IntlFormat.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : IntlFormat.verify .bound proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, IntlFormat.Pass .bound strict (script strict raw) :=
  IntlFormat.passBoth bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
