namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ModuleCache.Pass graph :=
  ModuleCache.sound (by kernel_rfl)

open JsProof.JSCert.Registered in
theorem composed : ∀ (W : Type) (world : W),
    TraversalCache.GraphObservation JsProof.Flow.Linear.machine world JsProof.Flow.Linear.machine graph :=
  fun _ world =>
    (TraversalCache.file JsProof.Flow.Linear.machine world JsProof.Flow.Linear.machine).mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
