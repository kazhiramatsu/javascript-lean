namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TemporalDay.Fragments.Snapshot body := temporalDaySnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem evaluated : TemporalDay.check proposal.program = true := by kernel_rfl
theorem proved : ∀ strict, TemporalDay.Fragments.Pass strict (script strict raw) :=
  TemporalDay.Fragments.pass proposal bind comment evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
