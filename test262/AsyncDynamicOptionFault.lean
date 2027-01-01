namespace Case0

def raw := include_str "Case0.raw"

theorem proved : ∀ strict, DynamicOption.Fault.Pass strict raw :=
  DynamicOption.Fault.sound (by kernel_rfl)

theorem composed : ∀ strict, DynamicOptionComposition.Fault.Pass strict raw :=
  fun mode => DynamicOptionComposition.Fault.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
