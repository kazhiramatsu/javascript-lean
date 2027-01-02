namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ∀ strict, DynamicDeferredAbrupt.Pass strict graph :=
  DynamicDeferredAbrupt.both (by kernel_rfl)

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool),
    DeferredReject.GraphObservation JsProof.Flow.Linear.machine strict graph :=
  fun strict =>
    (DeferredReject.file JsProof.Flow.Linear.machine).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
