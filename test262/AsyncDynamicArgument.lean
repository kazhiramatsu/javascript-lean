namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ∀ strict, DynamicArgument.Pass strict graph :=
  DynamicArgument.both (by kernel_rfl)

theorem composed : ∀ strict, DynamicArgumentComposition.Pass strict graph :=
  fun mode => DynamicArgumentComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
