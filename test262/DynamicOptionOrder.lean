namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ∀ strict, DynamicOption.Order.Pass strict graph :=
  DynamicOption.Order.sound (by kernel_rfl)

theorem composed : ∀ strict, DynamicOptionComposition.Order.Pass strict graph :=
  fun mode => DynamicOptionComposition.Order.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
