namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ModuleSourceRealm.Pass false graph :=
  ModuleSourceRealm.sound (by kernel_rfl)

open JsProof.JSCert.Registered in
theorem composed : ∀ sys : SourceSlots.Machine,
    SourceRealm.GraphObservation sys false graph :=
  fun sys =>
    (SourceRealm.file sys).mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
