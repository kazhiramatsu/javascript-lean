namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TemporalRelations.Snapshot body := temporalRelationsSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem evaluated : TemporalRelations.check proposal.program = true := by kernel_rfl
theorem proved : ∀ strict, TemporalRelations.Certified strict (script strict raw) :=
  TemporalRelations.prove proposal bind comment evaluated

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
