namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × JSONReviver.Program := jsonReviverSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : JSONReviver.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : JSONReviver.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem family : proposal.2.ordered = false := by kernel_rfl
theorem accepted : JSONReviver.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, JSONReviver.Pass false strict (script strict raw) :=
  JSONReviver.pass bind comment lex parse family accepted

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w
      JSONReviver.lexAll JSONReviver.parse strict (script strict raw)
      (fun p => p.ordered = false ∧ JSONReviverFile.Recording p) :=
  fun strict _ w => (JSONReviverFile.reviver JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
