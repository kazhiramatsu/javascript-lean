namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ArrayLocaleElements.Strict.Tokens × ArrayLocaleElements.Strict.Program :=
  arrayLocaleStrictSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ArrayLocaleElements.Strict.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ArrayLocaleElements.Strict.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem diagnostic : ArrayLocaleElements.Strict.Pass (script true raw) :=
  ArrayLocaleElements.Strict.pass bind comment lex parse

end Case0
#print axioms Case0.diagnostic
#eval echo Case0.raw
