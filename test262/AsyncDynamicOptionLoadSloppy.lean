namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : DynamicOption.Load.Pass false graph :=
  DynamicOption.Load.sound (by kernel_rfl)

end Case0
#print axioms Case0.proved
#eval echoGraph Case0.graph
