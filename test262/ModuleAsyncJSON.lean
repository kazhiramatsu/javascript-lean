namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ModuleJSON.Pass .asynchronous graph := ModuleJSON.sound (by kernel_rfl)

end Case0
#print axioms Case0.proved
#eval echoGraph Case0.graph
