namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IntlMathRange.Tokens × IntlMathRange.Program :=
  intlMathRangeSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IntlMathRange.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IntlMathRange.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : IntlMathRange.verify proposal.2 = true := by
  apply IntlMathRange.assembled
  · kernel_rfl
  · repeat
      apply IntlMathRange.Checked.cons
      · kernel_rfl
    exact IntlMathRange.Checked.nil
theorem proved : ∀ strict, IntlMathRange.Pass strict (script strict raw) :=
  IntlMathRange.passBoth bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
