namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : IntlNamedZone.Tokens × IntlNamedZone.Program :=
  intlNamedZoneSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : IntlNamedZone.lexAll body = .ok proposal.1 :=
  intlNamedZoneLex% "Case0.body"
theorem parse : IntlNamedZone.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : IntlNamedZone.verify .proposal proposal.2 = true := by kernel_rfl
theorem diagnostic : ∀ strict, IntlNamedZone.Pass .proposal strict (script strict raw) :=
  IntlNamedZone.passBoth bind comment lex parse evaluated

end Case0
#print axioms Case0.diagnostic
#eval echo Case0.raw
