namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ∀ strict, DynamicLeaf.Pass strict graph :=
  DynamicLeaf.both (by kernel_rfl)

theorem composed : ∀ strict, DynamicLeafComposition.Pass strict graph :=
  fun mode => DynamicLeafComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
