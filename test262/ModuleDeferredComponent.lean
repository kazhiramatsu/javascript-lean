namespace Case0

READERS

def graph : List Modules.File := [FILES]
def proposal : ModuleComponent.Program :=
  ⟨⟨input0.name,tree0⟩,⟨input1.name,tree1⟩,⟨input2.name,tree2⟩,⟨input3.name,tree3⟩,
   ⟨input4.name,tree4⟩,⟨input5.name,tree5⟩,⟨input6.name,tree6⟩,input7.name⟩

theorem parsed : ModuleComponent.Read.Reads graph proposal :=
  .graph STEPS

theorem names : ModuleSourceBinding.unique graph = true := by kernel_rfl
theorem scheduled : ModuleComponent.validate proposal = true := by kernel_rfl
theorem proved : ModuleComponent.Pass graph :=
  ModuleComponent.replay parsed names scheduled

open JsProof.JSCert.Registered in
theorem composed : ∀ (W : Type) (world : W),
    ComponentFile.GraphObservation JsProof.Flow.Linear.machine world graph :=
  fun _ world =>
    (ComponentFile.file JsProof.Flow.Linear.machine world).mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
