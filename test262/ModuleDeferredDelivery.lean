namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ModuleDelivery.Pass graph :=
  ModuleDelivery.sound (by kernel_rfl)

open JsProof.JSCert.Registered in
theorem composed : ∀ (W : Type) (world : W),
    DeferredDeliveryFile.GraphObservation JsProof.Flow.Linear.machine world graph :=
  fun _ world =>
    (DeferredDeliveryFile.file JsProof.Flow.Linear.machine world).mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
