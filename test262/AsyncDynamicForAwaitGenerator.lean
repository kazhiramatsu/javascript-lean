namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ∀ strict, DynamicStreams.Pass .generator strict graph :=
  DynamicStreams.sound (by kernel_rfl)

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    StreamFile.GraphObservation JsProof.Flow.Linear.machine w .generator strict graph :=
  fun strict _ w =>
    (StreamFile.file JsProof.Flow.Linear.machine w .generator strict graph).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
