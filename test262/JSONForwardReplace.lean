namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : JsProof.Test262.Runtime.Tokens × JSONForwardReplace.Program := jsonForwardReplaceSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : JSONForwardReplace.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : JSONForwardReplace.parse proposal.1 = some proposal.2 := by kernel_rfl
def basis := JSONForwardInputs.setup proposal.2.replacements
def jobs0 := JSONForwardReplace.schedule basis proposal.2.blocks
theorem initial : JSONForwardInputs.ready basis = true := by kernel_rfl
theorem seen0 : JSONForwardReplace.entry basis jobs0 = true := by kernel_rfl
def jobs1 := jobs0.tail
theorem seen1 : JSONForwardReplace.entry basis jobs1 = true := by kernel_rfl
def jobs2 := jobs1.tail
theorem seen2 : JSONForwardReplace.entry basis jobs2 = true := by kernel_rfl
def jobs3 := jobs2.tail
theorem seen3 : JSONForwardReplace.entry basis jobs3 = true := by kernel_rfl
def jobs4 := jobs3.tail
theorem seen4 : JSONForwardReplace.entry basis jobs4 = true := by kernel_rfl
def jobs5 := jobs4.tail
theorem seen5 : JSONForwardReplace.entry basis jobs5 = true := by kernel_rfl
def jobs6 := jobs5.tail
theorem seen6 : JSONForwardReplace.entry basis jobs6 = true := by kernel_rfl
def jobs7 := jobs6.tail
theorem seen7 : JSONForwardReplace.entry basis jobs7 = true := by kernel_rfl
def jobs8 := jobs7.tail
theorem seen8 : JSONForwardReplace.entry basis jobs8 = true := by kernel_rfl
def jobs9 := jobs8.tail
theorem seen9 : JSONForwardReplace.entry basis jobs9 = true := by kernel_rfl
def jobs10 := jobs9.tail
theorem complete : jobs10 = [] := by kernel_rfl
theorem accepted : JSONForwardReplace.check proposal.2 = true := by
  apply JSONForwardReplace.checked initial
  apply JSONForwardReplace.checked_cons seen0
  apply JSONForwardReplace.checked_cons seen1
  apply JSONForwardReplace.checked_cons seen2
  apply JSONForwardReplace.checked_cons seen3
  apply JSONForwardReplace.checked_cons seen4
  apply JSONForwardReplace.checked_cons seen5
  apply JSONForwardReplace.checked_cons seen6
  apply JSONForwardReplace.checked_cons seen7
  apply JSONForwardReplace.checked_cons seen8
  apply JSONForwardReplace.checked_cons seen9
  change jobs10.all (JSONForwardReplace.accepts basis) = true
  rw [complete]
  rfl
theorem proved : ∀ strict, JSONForwardReplace.Pass strict (script strict raw) :=
  JSONForwardReplace.pass bind comment lex parse accepted

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w
      JSONForwardReplace.lexAll JSONForwardReplace.parse strict (script strict raw)
      JSONForwardReplaceFile.Evidence :=
  fun strict _ w => (JSONForwardReplaceFile.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
