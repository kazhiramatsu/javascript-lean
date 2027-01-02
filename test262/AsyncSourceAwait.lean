namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ModuleSourceAwait.Pass graph :=
  ModuleSourceAwait.sound (by kernel_rfl)

open JsProof.JSCert.Registered in
theorem composed : ∀ sys : SourceSlots.Machine,
    SourceAwait.Observation sys graph :=
  fun sys => (SourceAwait.file sys graph).mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
