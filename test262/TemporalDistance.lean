namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : TemporalDistance.Staged.Certificate body :=
  temporalDistanceSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem proved : ∀ strict, TemporalDistance.Staged.Pass strict (script strict raw) :=
  TemporalDistance.Staged.pass proposal bind comment

theorem composed : ∀ strict, TemporalDistanceComposition.Pass strict (script strict raw) :=
  fun mode => TemporalDistanceComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
