namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IntlSegmentOffset.Tokens × IntlSegmentOffset.Program :=
  intlSegmentOffsetSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IntlSegmentOffset.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : IntlSegmentOffset.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : IntlSegmentOffset.verify false proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, IntlSegmentOffset.Pass false strict (script strict raw) :=
  IntlSegmentOffset.passBoth bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
