namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ModulePayload.Pass .bytes graph :=
  ModulePayload.sound (by kernel_rfl)

open JsProof.JSCert.Registered in
theorem composed : ∀ world : JsProof.Objects.ImmutableBuffer.Block,
    Payload.GraphObservation JsProof.Flow.Linear.machine world .bytes graph :=
  fun world =>
    (Payload.file JsProof.Flow.Linear.machine world).mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
