namespace Case0

READERS

def graph : List Modules.File := [FILES]
def proposal : ModuleOverlap.Program := ⟨input0.name,tree0,[ENTRIES]⟩

theorem parsed : ModuleOverlap.Read.Reads graph proposal :=
  .graph (ModuleSourceBinding.Read.parsed read0) STEPS

theorem names : ModuleSourceBinding.unique graph = true := by kernel_rfl
theorem exits : ModuleOverlap.validate proposal = true := by kernel_rfl
theorem proved : ModuleOverlap.Pass graph :=
  ModuleOverlap.replay parsed names exits

end Case0
#print axioms Case0.proved
#eval echoGraph Case0.graph
