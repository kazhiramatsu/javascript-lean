namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ModuleJSON.Pass .asynchronous graph := ModuleJSON.sound (by kernel_rfl)

open JsProof.JSCert.Registered in
theorem composed : ModuleJSONFile.GraphObservation JsProof.Flow.Linear.machine JsProof.Flow.Linear.machine .asynchronous graph :=
  (ModuleJSONFile.file JsProof.Flow.Linear.machine JsProof.Flow.Linear.machine).mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
