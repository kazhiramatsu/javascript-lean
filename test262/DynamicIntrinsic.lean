namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ∀ strict, DynamicIntrinsic.Pass strict graph :=
  DynamicIntrinsic.sound (by kernel_rfl)

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    IntrinsicFile.Observation JsProof.Flow.Linear.machine w strict graph :=
  fun strict _ w =>
    (IntrinsicFile.file JsProof.Flow.Linear.machine w strict graph).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
