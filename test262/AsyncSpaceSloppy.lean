namespace Case0

def graph : List Modules.File := [GRAPH]
def count : Nat := OBSERVATIONS
def tokens : ModuleImportSpace.Tokens := importSpaceTokens% "Case0.raw" "script"

theorem scanned : ModuleImportSpace.scanned (.script false) graph = some tokens := by kernel_rfl
theorem evaluated : ModuleImportSpace.fromCount (.script false) graph tokens count = true := by kernel_rfl

theorem proved : ModuleImportSpace.Observes (.script false) graph count :=
  ModuleImportSpace.fromCount_sound scanned evaluated

theorem composed : ModuleSpaceComposition.Observes (.script false) graph count :=
  ModuleSpaceComposition.observes_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echoGraph Case0.graph
