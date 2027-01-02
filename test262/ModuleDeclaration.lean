namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ModuleClient.Pass .declaration graph :=
  ModuleClient.sound (by kernel_rfl)

open JsProof.JSCert.Registered in
theorem composed : ∀ (W : Type) (world : W),
    ModuleClients.GraphObservation JsProof.Flow.Linear.machine world .declaration graph :=
  fun _ world =>
    (ModuleClients.file JsProof.Flow.Linear.machine world).mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
