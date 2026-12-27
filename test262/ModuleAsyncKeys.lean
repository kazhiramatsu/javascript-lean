namespace Case0

def graph : List Modules.File := [GRAPH]
def header := include_str "Case0.header"
def body := include_str "Case0.body"

theorem proved : ModuleAwaitKeys.Pass graph :=
  ModuleAwaitKeys.sound (header := header) (body := body) (by kernel_rfl)

end Case0
#print axioms Case0.proved
#eval echoGraph Case0.graph
