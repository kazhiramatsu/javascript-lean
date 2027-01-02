namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ModuleImportCatch.Pass graph :=
  ModuleImportCatch.sound (by kernel_rfl)

open JsProof.JSCert.Registered in
theorem composed : ∀ (W : Type) (world : W),
    ImportCatch.GraphObservation JsProof.Flow.Linear.machine world graph :=
  fun _ world =>
    (ImportCatch.file JsProof.Flow.Linear.machine world).mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
