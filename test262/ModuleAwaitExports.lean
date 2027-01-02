namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ModuleImportValues.Pass false graph :=
  ModuleImportValues.sound (by kernel_rfl)

open JsProof.JSCert.Registered in
theorem composed : ∀ (W : Type) (world : W),
    ImportValues.Observations JsProof.Flow.Linear.machine JsProof.Flow.Linear.machine world false graph :=
  fun _ world =>
    (ImportValues.file JsProof.Flow.Linear.machine JsProof.Flow.Linear.machine world).mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
