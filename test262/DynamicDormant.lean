namespace Case0

def raw := include_str "Case0.raw"

theorem proved : ∀ strict, DynamicDormant.Observes strict raw RETURN_CLOSURE :=
  DynamicDormant.measured (by kernel_rfl)

theorem composed : ∀ strict, DynamicDormantComposition.Observes strict raw RETURN_CLOSURE :=
  fun mode => DynamicDormantComposition.observes_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
