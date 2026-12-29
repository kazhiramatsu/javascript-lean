namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ModuleImportCatch.Pass graph :=
  ModuleImportCatch.sound (by kernel_rfl)

end Case0
#print axioms Case0.proved
#eval echoGraph Case0.graph
