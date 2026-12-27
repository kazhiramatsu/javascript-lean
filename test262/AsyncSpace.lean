namespace Case0

def graph : List Modules.File := [GRAPH]
def count : Nat := OBSERVATIONS
def tokens : ModuleImportSpace.Tokens := importSpaceTokens% "Case0.raw" "script"

theorem scanned : ModuleImportSpace.scanned (.script false) graph = some tokens := by kernel_rfl
theorem evaluated : ModuleImportSpace.fromCount (.script false) graph tokens count = true := by kernel_rfl
theorem strictResult :
    ModuleImportSpace.fromCount (.script true) graph tokens count = true := by kernel_rfl

theorem proved : ∀ b, ModuleImportSpace.Observes (.script b) graph count :=
  ModuleImportSpace.fromCount_both scanned evaluated strictResult

end Case0
#print axioms Case0.proved
#eval echoGraph Case0.graph
