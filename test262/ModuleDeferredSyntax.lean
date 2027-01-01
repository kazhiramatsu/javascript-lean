namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ModuleDeferredGraph.Pass false false graph :=
  ModuleDeferredGraph.sound (by kernel_rfl)

theorem composed : ModuleDeferredGraphComposition.Pass false false graph :=
  ModuleDeferredGraphComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
