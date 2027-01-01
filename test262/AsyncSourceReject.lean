namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ∀ strict, DynamicSource.Pass strict graph :=
  DynamicSource.both (by kernel_rfl)

theorem composed : ∀ strict, DynamicSourceComposition.Pass strict graph :=
  fun mode => DynamicSourceComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
