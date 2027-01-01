namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ModuleThen.Pass ⟨.module,false⟩ graph := ModuleThen.sound (by kernel_rfl)

theorem composed : ModuleThenComposition.Pass ⟨.module,false⟩ graph :=
  ModuleThenComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
