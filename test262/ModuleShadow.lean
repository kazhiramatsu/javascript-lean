namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ModuleShadow.Pass graph :=
  ModuleShadow.sound (by kernel_rfl)

open JsProof.JSCert.Registered in
theorem composed : ∀ (W : Type) (world : W),
    ShadowImport.GraphObservation JsProof.Flow.Linear.machine JsProof.Flow.Linear.machine world graph :=
  fun _ world =>
    (ShadowImport.file JsProof.Flow.Linear.machine JsProof.Flow.Linear.machine world).mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
