namespace Case0

def raw := include_str "Case0.raw"

theorem proved : ∀ strict, DynamicOption.Abrupt.Pass strict raw :=
  DynamicOption.Abrupt.sound (by kernel_rfl)

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
