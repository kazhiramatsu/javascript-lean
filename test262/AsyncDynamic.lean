namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ∀ strict, ModuleDynamic.Pass (.script strict) none graph :=
  ModuleDynamic.both (by kernel_rfl)

theorem composed : ∀ strict, ModuleDynamicComposition.Pass (.script strict) none graph :=
  fun mode => ModuleDynamicComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
