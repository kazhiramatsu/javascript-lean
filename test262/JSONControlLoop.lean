namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × JSONControlLoop.Program := jsonControlLoopSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : JSONControlLoop.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : JSONControlLoop.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem setup : JSONControlLoop.configured proposal.2 = true := by kernel_rfl
theorem cut0 : JSONControlLoop.Part proposal.2 0 := by
  unfold JSONControlLoop.Part
  kernel_rfl
theorem cut1 : JSONControlLoop.Part proposal.2 1 := by
  unfold JSONControlLoop.Part
  kernel_rfl
theorem cut2 : JSONControlLoop.Part proposal.2 2 := by
  unfold JSONControlLoop.Part
  kernel_rfl
theorem cut3 : JSONControlLoop.Part proposal.2 3 := by
  unfold JSONControlLoop.Part
  kernel_rfl
theorem cut4 : JSONControlLoop.Part proposal.2 4 := by
  unfold JSONControlLoop.Part
  kernel_rfl
theorem cut5 : JSONControlLoop.Part proposal.2 5 := by
  unfold JSONControlLoop.Part
  kernel_rfl
theorem cut6 : JSONControlLoop.Part proposal.2 6 := by
  unfold JSONControlLoop.Part
  kernel_rfl
theorem suffix : JSONControlLoop.Remaining proposal.2 7 := by
  unfold JSONControlLoop.Remaining
  kernel_rfl
theorem accepted : JSONControlLoop.check proposal.2 = true :=
  JSONControlLoop.checked setup cut0 cut1 cut2 cut3 cut4 cut5 cut6 suffix
theorem proved : ∀ strict, JSONControlLoop.Pass strict (script strict raw) :=
  JSONControlLoop.pass bind comment lex parse accepted

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w
      JSONControlLoop.lexAll JSONControlLoop.parse strict (script strict raw)
      JSONControlFile.Evidence :=
  fun strict _ w => (JSONControlFile.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
