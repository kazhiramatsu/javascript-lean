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

open JsProof.JSCert.Registered in
theorem composed : ∀ (W : Type) (world : W),
    TraversalOverlap.GraphObservation JsProof.Flow.Linear.machine world graph :=
  fun _ world =>
    (TraversalOverlap.file JsProof.Flow.Linear.machine world).mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
