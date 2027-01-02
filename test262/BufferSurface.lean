namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × BufferSurface.Program :=
  bufferSurface% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : BufferSurface.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : BufferSurface.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : BufferSurface.approved false proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, BufferSurface.Verified false strict (script strict raw) :=
  BufferSurface.verified bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w BufferSurface.lex BufferSurface.parse strict (script strict raw)
      (fun p => p.helper = false ∧ ∃ os, ImmutableSurfaceFile.Evidence p os) :=
  fun strict _ w =>
    (ImmutableSurfaceFile.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
