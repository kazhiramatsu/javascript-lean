namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ModuleDeferredGraph.Pass false false graph :=
  ModuleDeferredGraph.sound (by kernel_rfl)

end Case0
#print axioms Case0.proved
#eval echoGraph Case0.graph
