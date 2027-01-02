namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ModuleSourceIndirect.Pass graph :=
  ModuleSourceIndirect.sound (by kernel_rfl)

open JsProof.JSCert.Registered in
theorem composed : ∀ (W : Type) (s : W),
    SourceIndirect.Observation JsProof.Flow.Linear.machine s graph :=
  fun _ s => (SourceIndirect.file JsProof.Flow.Linear.machine s graph).mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
