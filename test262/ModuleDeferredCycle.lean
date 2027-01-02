namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ModuleSync.Pass false graph :=
  ModuleSync.sound (by kernel_rfl)

open JsProof.JSCert.Registered in
theorem composed : ∀ (W : Type) (world : W),
    SyncFile.GraphObservation JsProof.Flow.Linear.machine world false graph :=
  fun _ world =>
    (SyncFile.file JsProof.Flow.Linear.machine world).mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
