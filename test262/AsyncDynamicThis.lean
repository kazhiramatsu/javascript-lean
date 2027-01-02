namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ∀ strict, DynamicThis.Pass strict graph :=
  DynamicThis.sound (by kernel_rfl)

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    ThisFile.GraphObservation JsProof.Flow.Linear.machine w strict graph :=
  fun strict _ w =>
    (ThisFile.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
