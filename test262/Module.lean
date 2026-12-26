namespace Case0

def graph : List Modules.File := [GRAPH]

theorem «module» : Modules.Pass graph EXPECTED := Modules.sound (by kernel_rfl)

end Case0
#print axioms Case0.module
#eval echoGraph Case0.graph
