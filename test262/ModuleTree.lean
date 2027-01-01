namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ModuleTree.Pass graph := ModuleTree.sound (by kernel_rfl)

theorem composed : ModuleTreeComposition.Pass graph :=
  ModuleTreeComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
