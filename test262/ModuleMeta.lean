namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ModuleMeta.Pass graph := ModuleMeta.sound (by kernel_rfl)

theorem composed : ModuleMetaComposition.Pass graph :=
  ModuleMetaComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
