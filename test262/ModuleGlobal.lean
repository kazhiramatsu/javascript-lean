namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ModuleGlobal.Pass graph := ModuleGlobal.sound (by kernel_rfl)

theorem composed : ModuleGlobalComposition.Pass graph :=
  ModuleGlobalComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
