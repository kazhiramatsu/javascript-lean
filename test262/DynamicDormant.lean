namespace Case0

def raw := include_str "Case0.raw"

theorem proved : ∀ strict, DynamicDormant.Observes strict raw RETURN_CLOSURE :=
  DynamicDormant.measured (by kernel_rfl)

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
