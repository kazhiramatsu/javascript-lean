namespace Case0

def graph : List Modules.File := [GRAPH]

theorem proved : ModuleOrder.Evidence false graph := ModuleOrder.sound (by kernel_rfl)

open JsProof.JSCert.Registered in
theorem composed : ∀ (W : Type) (world : W),
    OrderFile.Compared JsProof.Flow.Linear.machine world false graph :=
  fun _ world =>
    (OrderFile.file JsProof.Flow.Linear.machine world).mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
