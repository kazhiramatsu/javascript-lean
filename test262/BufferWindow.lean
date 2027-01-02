namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × BufferWindow.Program :=
  bufferWindow% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : BufferWindow.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : BufferWindow.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : BufferWindow.approved false proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, BufferWindow.Verified false strict (script strict raw) :=
  BufferWindow.verified bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w BufferWindow.lex BufferWindow.parse strict (script strict raw)
      (fun p => p.helper = false ∧ ∃ os, ImmutableWindowFile.Evidence p os) :=
  fun strict _ w =>
    (ImmutableWindowFile.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
