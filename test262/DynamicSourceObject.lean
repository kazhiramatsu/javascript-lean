namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ∀ strict, DynamicSourceObject.Pass strict graph :=
  DynamicSourceObject.both (by kernel_rfl)

theorem composed : ∀ strict, DynamicSourceObjectComposition.Pass strict graph :=
  fun mode => DynamicSourceObjectComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
