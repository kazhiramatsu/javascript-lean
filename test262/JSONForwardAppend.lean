namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × JSONForwardAppend.Program := jsonForwardAppendSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : JSONForwardAppend.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : JSONForwardAppend.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem accepted : JSONForwardAppend.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, JSONForwardAppend.Pass strict (script strict raw) :=
  JSONForwardAppend.pass bind comment lex parse accepted

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w
      JSONForwardAppend.lexAll JSONForwardAppend.parse strict (script strict raw)
      (JSONSeries.Covered JSONForwardAppendFile.Run ModuleJSON.Data.initial) :=
  fun strict _ w => (JSONForwardAppendFile.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
