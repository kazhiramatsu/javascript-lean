namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : DynamicMeta.Pass graph :=
  DynamicMeta.sound (by kernel_rfl)

open JsProof.JSCert.Registered in
theorem composed : ∀ (W : Type) (w : W) (V : Type) (v : V),
    MetaFile.GraphObservation JsProof.Flow.Linear.machine w JsProof.Flow.Linear.machine v graph :=
  fun _ w _ v =>
    (MetaFile.file JsProof.Flow.Linear.machine w JsProof.Flow.Linear.machine v).mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
