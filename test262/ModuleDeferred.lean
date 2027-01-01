namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ModuleDeferred.Pass false graph :=
  ModuleDeferred.sound (by kernel_rfl)

theorem composed : ModuleDeferredComposition.Pass false graph :=
  ModuleDeferredComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
