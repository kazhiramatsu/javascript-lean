namespace Case0

def raw := include_str "Case0.raw"

theorem proved : ∀ strict, DynamicOption.Fault.Pass strict raw :=
  DynamicOption.Fault.sound (by kernel_rfl)

end Case0
#print axioms Case0.proved
#eval echo Case0.raw
