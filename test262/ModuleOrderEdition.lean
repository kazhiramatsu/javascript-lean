namespace Case0

def graph : List Modules.File := [GRAPH]

theorem diagnostic : ModuleOrder.Evidence true graph := ModuleOrder.sound (by kernel_rfl)

open JsProof.JSCert.Registered in
theorem composed : ∀ (W : Type) (world : W),
    OrderFile.Compared JsProof.Flow.Linear.machine world true graph :=
  fun _ world => (OrderFile.file JsProof.Flow.Linear.machine world).mp diagnostic

end Case0
#print axioms Case0.diagnostic
#print axioms Case0.composed
#eval echoGraph Case0.graph
