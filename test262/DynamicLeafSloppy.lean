namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : DynamicLeaf.Pass false graph :=
  DynamicLeaf.sound (by kernel_rfl)

theorem composed : DynamicLeafComposition.Pass false graph :=
  DynamicLeafComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
