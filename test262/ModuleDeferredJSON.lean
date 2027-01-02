namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ModuleMirror.Pass .json graph :=
  ModuleMirror.sound (by kernel_rfl)

open JsProof.JSCert.Registered in
theorem composed : MirrorFile.GraphObservation JsProof.Flow.Linear.machine JsProof.Flow.Linear.machine .json graph :=
  (MirrorFile.file JsProof.Flow.Linear.machine JsProof.Flow.Linear.machine).mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
