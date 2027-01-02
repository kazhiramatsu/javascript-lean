namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ∀ strict, DynamicReuse.Pass .sameNamespace strict graph :=
  DynamicReuse.sound (by kernel_rfl)

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    ReuseFile.ScriptObservation JsProof.Flow.Linear.machine w .sameNamespace strict graph :=
  fun strict _ w =>
    (ReuseFile.script JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
