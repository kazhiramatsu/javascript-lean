namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ModuleImportFailure.Pass graph :=
  ModuleImportFailure.sound (by kernel_rfl)

open JsProof.JSCert.Registered in
theorem composed : ∀ (W : Type) (world : W),
    ImportAbort.GraphObservation JsProof.Flow.Linear.machine JsProof.Flow.Linear.machine world graph :=
  fun _ world =>
    (ImportAbort.file JsProof.Flow.Linear.machine JsProof.Flow.Linear.machine world).mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
