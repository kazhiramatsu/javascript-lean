namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ModuleBindings.Pass graph := ModuleBindings.sound (by kernel_rfl)

theorem composed : ModuleBindingsComposition.Pass graph :=
  ModuleBindingsComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
