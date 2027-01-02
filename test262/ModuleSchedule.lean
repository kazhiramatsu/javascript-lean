namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ModuleSchedule.Pass false graph :=
  ModuleSchedule.sound (by kernel_rfl)

open JsProof.JSCert.Registered in
theorem composed : ∀ (W : Type) (world : W),
    TraversalSchedule.GraphObservation JsProof.Flow.Linear.machine world JsProof.Flow.Linear.machine false graph :=
  fun _ world =>
    (TraversalSchedule.file JsProof.Flow.Linear.machine world JsProof.Flow.Linear.machine).mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
