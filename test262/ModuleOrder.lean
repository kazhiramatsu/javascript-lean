namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ModuleOrder.Evidence false graph := ModuleOrder.sound (by kernel_rfl)

end Case0
#print axioms Case0.proved
#eval echoGraph Case0.graph
