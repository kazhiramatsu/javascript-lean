namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ∀ mode, ModuleImportSpace.Observes (.script mode) graph OBSERVATIONS :=
  ModuleImportSpace.counted_both (by kernel_rfl)

end Case0
#print axioms Case0.proved
#eval echoGraph Case0.graph
