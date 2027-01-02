namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ∀ strict, DynamicDeferred.Pass strict graph :=
  DynamicDeferred.both (by kernel_rfl)

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    DeferredLeaf.GraphObservation JsProof.Flow.Linear.machine w strict graph :=
  fun strict _ w =>
    (DeferredLeaf.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
