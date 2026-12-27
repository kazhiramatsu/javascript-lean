namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ∀ strict, DynamicOnce.Pass .self strict graph :=
  DynamicOnce.sound (by kernel_rfl)

end Case0
#print axioms Case0.proved
#eval echoGraph Case0.graph
