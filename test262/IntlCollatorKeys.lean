namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IntlCollatorKeys.Tokens × IntlCollatorKeys.Program :=
  intlCollatorKeysSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IntlCollatorKeys.lexAll body = .ok proposal.1 :=
  intlCollatorKeysLex% "Case0.body"
theorem parse : IntlCollatorKeys.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : IntlCollatorKeys.verify .optional proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, IntlCollatorKeys.Pass .optional strict (script strict raw) :=
  IntlCollatorKeys.passBoth bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
