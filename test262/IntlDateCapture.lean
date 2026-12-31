namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IntlDateCapture.Tokens × IntlDateCapture.Program :=
  intlDateCaptureSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IntlDateCapture.lexAll body = .ok proposal.1 :=
  intlDateCaptureLex% "Case0.body"
theorem parse : IntlDateCapture.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : IntlDateCapture.verify proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, IntlDateCapture.Pass strict (script strict raw) :=
  IntlDateCapture.passBoth bind comment lex parse evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
