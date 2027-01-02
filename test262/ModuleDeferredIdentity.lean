namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ModuleIdentity.Pass graph :=
  ModuleIdentity.sound (by kernel_rfl)

open JsProof.JSCert.Registered in
theorem composed : ∀ (W : Type) (world : W),
    IdentityFile.GraphObservation JsProof.Flow.Linear.machine world graph :=
  fun _ world =>
    (IdentityFile.file JsProof.Flow.Linear.machine world).mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
