namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ModuleAsync.Tokens × ModuleAsync.Program := moduleAsyncSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ModuleAsync.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ModuleAsync.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ModuleAsync.check proposal.2 = true := by kernel_rfl
theorem proved : ModuleAsync.Pass raw := ModuleAsync.pass bind comment lex parse evaluated

theorem composed : ModuleAsyncComposition.Pass raw :=
  ModuleAsyncComposition.pass_iff.mpr proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
