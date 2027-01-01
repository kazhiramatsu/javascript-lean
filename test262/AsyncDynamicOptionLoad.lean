namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ∀ strict, DynamicOption.Load.Pass strict graph :=
  DynamicOption.Load.both (by kernel_rfl)

theorem composed : ∀ strict, DynamicOptionComposition.Load.Pass strict graph :=
  fun mode => DynamicOptionComposition.Load.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
