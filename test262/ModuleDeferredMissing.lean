namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ModuleMissing.Pass graph :=
  ModuleMissing.sound (by kernel_rfl)

open JsProof.JSCert.Registered in
theorem composed : ∀ (W : Type) (world : W),
    MissingFile.GraphObservation JsProof.Flow.Linear.machine world graph :=
  fun _ world =>
    (MissingFile.file JsProof.Flow.Linear.machine world).mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
