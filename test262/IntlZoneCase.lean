namespace Case0

def header := include_str "Case0.header"
def proposal : IntlZoneCase.Source := intlZoneCaseSnapshot% "Case0.body"
def body := proposal.body
def raw := header ++ body

theorem comment : headerOK header = true := by kernel_rfl
theorem checked : IntlZoneCase.verify proposal = true := by kernel_rfl
theorem diagnostic : ∀ strict, IntlZoneCase.Diagnosis strict (script strict raw) :=
  IntlZoneCase.both comment checked

end Case0
#print axioms Case0.diagnostic
#eval echo Case0.raw
