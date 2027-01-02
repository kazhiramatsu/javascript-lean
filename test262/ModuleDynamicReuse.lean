namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : DynamicReuse.ModulePass graph :=
  DynamicReuse.moduleSound (by kernel_rfl)

open JsProof.JSCert.Registered in
theorem composed : ∀ (W : Type) (w : W),
    ReuseFile.GraphObservation JsProof.Flow.Linear.machine w graph :=
  fun _ w =>
    (ReuseFile.file JsProof.Flow.Linear.machine w).mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
