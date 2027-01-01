namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : DynamicArgument.Pass false graph :=
  DynamicArgument.sound (by kernel_rfl)

theorem composed : DynamicArgumentComposition.Pass false graph :=
  DynamicArgumentComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
