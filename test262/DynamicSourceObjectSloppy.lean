namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : DynamicSourceObject.Pass false graph :=
  DynamicSourceObject.sound (by kernel_rfl)

theorem composed : DynamicSourceObjectComposition.Pass false graph :=
  DynamicSourceObjectComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
