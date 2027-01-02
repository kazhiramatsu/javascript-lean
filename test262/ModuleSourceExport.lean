namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ModuleSourceBinding.Pass (graph.length == 4) graph :=
  ModuleSourceBinding.sound (by kernel_rfl)

open JsProof.JSCert.Registered in
theorem composed : ∀ sys : SourceSlots.Machine,
    SourceExport.GraphObservation sys (graph.length == 4) graph :=
  fun sys =>
    (SourceExport.file sys).mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
