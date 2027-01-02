namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ModuleSourceRefusal.Pass graph :=
  ModuleSourceRefusal.sound (by kernel_rfl)

open JsProof.JSCert.Registered in
theorem composed : ∀ (W : Type) (s : W),
    SourceRefusal.Observation JsProof.Flow.Linear.machine s graph :=
  fun _ s => (SourceRefusal.file JsProof.Flow.Linear.machine s graph).mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
