namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : DynamicOption.Load.Pass false graph :=
  DynamicOption.Load.sound (by kernel_rfl)

theorem composed : DynamicOptionComposition.Load.Pass false graph :=
  DynamicOptionComposition.Load.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
