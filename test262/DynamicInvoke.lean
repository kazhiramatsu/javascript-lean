namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ∀ strict, DynamicInvoke.Pass strict graph :=
  DynamicInvoke.sound (by kernel_rfl)

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    InvokeFile.GraphObservation JsProof.Flow.Linear.machine w JsProof.Flow.Linear.machine strict graph :=
  fun strict _ w =>
    (InvokeFile.file JsProof.Flow.Linear.machine w JsProof.Flow.Linear.machine).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
