namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ∀ strict, DynamicReuse.Pass .identity strict graph :=
  DynamicReuse.sound (by kernel_rfl)

end Case0
#print axioms Case0.proved
#eval echoGraph Case0.graph
