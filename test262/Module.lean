namespace Case0

def graph : List Modules.File := [GRAPH]

def expected : Modules.Expected := EXPECTED

theorem «module» : Modules.Pass graph expected := Modules.sound (by kernel_rfl)

open JsProof.JSCert.Registered in
theorem moduleRun : ∀ (W Q R : Type) (sys : JsProof.Flow.System (List Modules.Event × W) Q R)
    (s : W) (before : List Modules.Event),
    ∃ root rest db status after, graph = root :: rest ∧ Modules.fileFormat root.name = some .javascript ∧
      Modules.table graph = some db ∧ Modules.Links db root.name status ∧
      JsProof.Flow.Runs sys (ModuleGraph.linked db root.name status)
        (before,s) (some expected) (after,s) :=
  fun _ _ _ sys s before =>
    (ModuleGraph.graph_iff (sys := sys) (s := s) (before := before)).mp «module»

end Case0
#print axioms Case0.module
#print axioms Case0.moduleRun
#eval echoGraph Case0.graph
