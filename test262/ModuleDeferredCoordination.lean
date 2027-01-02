namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ModuleCoordination.Pass graph :=
  ModuleCoordination.sound (by kernel_rfl)

open JsProof.JSCert.Registered in
theorem composed : ∀ (W : Type) (world : W),
    CoordinationFile.GraphObservation JsProof.Flow.Linear.machine world graph :=
  fun _ world =>
    (CoordinationFile.file JsProof.Flow.Linear.machine world).mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
