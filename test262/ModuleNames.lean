namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ModuleNames.Pass graph := ModuleNames.sound (by kernel_rfl)

theorem composed : ModuleNamesComposition.Pass graph :=
  ModuleNamesComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
