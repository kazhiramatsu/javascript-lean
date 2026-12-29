namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ModuleSourceBinding.Pass (graph.length == 4) graph :=
  ModuleSourceBinding.sound (by kernel_rfl)

end Case0
#print axioms Case0.proved
#eval echoGraph Case0.graph
