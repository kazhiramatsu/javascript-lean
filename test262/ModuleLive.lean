namespace Case0

READERS

def graph : List Modules.File := input0 :: [REST]
def units : ModuleLive.Graph := [UNITS]

theorem parsed : ModuleLive.Reads graph units :=
  STEPS

theorem execution : (ModuleLive.complete units input0.name).isSome = true := by kernel_rfl
theorem proved : ModuleLive.Pass graph :=
  ModuleLive.staged (entry := input0) (rest := [REST]) (by kernel_rfl) parsed execution

end Case0
#print axioms Case0.proved
#eval echoGraph Case0.graph
