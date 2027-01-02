namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : DynamicOnce.ModulePass graph :=
  DynamicOnce.moduleSound (by kernel_rfl)

open JsProof.JSCert.Registered in
theorem composed : ∀ (W : Type) (w : W),
    OnceFile.GraphObservation JsProof.Flow.Linear.machine w graph :=
  fun _ w =>
    (OnceFile.file JsProof.Flow.Linear.machine w).mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
