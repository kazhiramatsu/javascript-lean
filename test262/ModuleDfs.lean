namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ModuleDfs.Pass graph :=
  ModuleDfs.sound (by kernel_rfl)

open JsProof.JSCert.Registered in
theorem composed : ∀ (W : Type) (world : W),
    TraversalDfs.GraphObservation JsProof.Flow.Linear.machine world JsProof.Flow.Linear.machine JsProof.Flow.Linear.machine graph :=
  fun _ world =>
    (TraversalDfs.file JsProof.Flow.Linear.machine world JsProof.Flow.Linear.machine JsProof.Flow.Linear.machine).mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
