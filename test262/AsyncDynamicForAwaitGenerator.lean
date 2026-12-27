namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ∀ strict, DynamicStreams.Pass .generator strict graph :=
  DynamicStreams.sound (by kernel_rfl)

end Case0
#print axioms Case0.proved
#eval echoGraph Case0.graph
