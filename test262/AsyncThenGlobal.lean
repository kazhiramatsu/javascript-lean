namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ∀ strict, ModuleThen.Pass ⟨.script strict,true⟩ graph :=
  ModuleThen.both (by kernel_rfl)

theorem composed : ∀ strict, ModuleThenComposition.Pass ⟨.script strict,true⟩ graph :=
  fun mode => ModuleThenComposition.pass_iff.mpr (proved mode)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
