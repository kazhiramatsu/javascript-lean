namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : DynamicDeferred.Pass false graph :=
  DynamicDeferred.sound (by kernel_rfl)

open JsProof.JSCert.Registered in
theorem composed : ∀ (W : Type) (w : W),
    DeferredLeaf.GraphObservation JsProof.Flow.Linear.machine w false graph :=
  fun _ w =>
    (DeferredLeaf.file JsProof.Flow.Linear.machine w).mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
