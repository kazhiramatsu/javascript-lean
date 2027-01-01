namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ModuleBindings.RawPass graph := ModuleBindings.raw_sound (by kernel_rfl)

theorem composed : ModuleBindingsComposition.RawPass graph :=
  ModuleBindingsComposition.raw_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
