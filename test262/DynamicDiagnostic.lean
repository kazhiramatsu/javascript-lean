namespace Case0

def graph : List Modules.File := [GRAPH]

theorem diagnostic : ∀ strict, DynamicDiagnostic.Pass KIND strict graph :=
  DynamicDiagnostic.both (by kernel_rfl)

end Case0
#print axioms Case0.diagnostic
#eval echoGraph Case0.graph
