namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TemporalMonthCap.Snapshot body := temporalMonthCapSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem evaluated : TemporalMonthCap.check proposal.program = true := by kernel_rfl
theorem proved : ∀ strict, TemporalMonthCap.Certified strict (script strict raw) :=
  TemporalMonthCap.prove proposal bind comment evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
