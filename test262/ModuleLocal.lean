namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ModuleLocal.Tokens × ModuleLocal.Program := moduleLocalSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ModuleLocal.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ModuleLocal.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ModuleLocal.check proposal.2 = true := by kernel_rfl
theorem proved : ModuleLocal.Pass raw := ModuleLocal.pass bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ModuleLocals.Loaded JsProof.Flow.Linear.machine raw :=
  (ModuleLocals.file JsProof.Flow.Linear.machine).mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
