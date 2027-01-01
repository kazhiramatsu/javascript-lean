namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ModuleDynamic.Pass .module none graph := ModuleDynamic.sound (by kernel_rfl)

theorem composed : ModuleDynamicComposition.Pass .module none graph :=
  ModuleDynamicComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
