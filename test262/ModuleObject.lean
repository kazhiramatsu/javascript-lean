namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ModuleObject.Pass graph :=
  ModuleObject.sound (by kernel_rfl)

open JsProof.JSCert.Registered in
theorem composed : ∀ (W : Type) (world : W),
    ModuleObjects.GraphObservation JsProof.Flow.Linear.machine world graph :=
  fun _ world =>
    (ModuleObjects.file JsProof.Flow.Linear.machine world).mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
