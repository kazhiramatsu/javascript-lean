namespace Case0

def graph : List Modules.File := [GRAPH]
def header := include_str "Case0.header"
def body := include_str "Case0.body"

theorem proved : ModuleAwaitKeys.Pass graph :=
  ModuleAwaitKeys.sound (header := header) (body := body) (by kernel_rfl)

theorem composed : TlaKeyComposition.Pass graph :=
  TlaKeyComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
