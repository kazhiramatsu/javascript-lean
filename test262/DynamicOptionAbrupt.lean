namespace Case0

def raw := include_str "Case0.raw"

theorem proved : ∀ strict, DynamicOption.Abrupt.Pass strict raw :=
  DynamicOption.Abrupt.sound (by kernel_rfl)

theorem composed : ∀ strict, DynamicOptionComposition.Abrupt.Pass strict raw :=
  fun mode => DynamicOptionComposition.Abrupt.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
