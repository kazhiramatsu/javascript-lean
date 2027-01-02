namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ArrayLocked.Tokens × ArrayLocked.Program :=
  arrayLockedSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ArrayLocked.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ArrayLocked.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ArrayLocked.verify none proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ArrayLocked.Pass none strict (script strict raw) :=
  ArrayLocked.passBoth bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w ArrayLocked.lexAll ArrayLocked.parse strict (script strict raw) (ArrayLockVM.Checked (none)) :=
  fun strict _ w =>
    ((ArrayLockVM.file (sys := JsProof.Flow.Linear.machine) (s := w)).mp (proved strict)).2

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
