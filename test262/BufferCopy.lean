namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × BufferCopy.Program :=
  bufferCopy% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : BufferCopy.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : BufferCopy.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : BufferCopy.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, BufferCopy.Pass strict (script strict raw) :=
  BufferCopy.pass_both bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w BufferCopy.lex BufferCopy.parse strict (script strict raw)
      ImmutableCopyFile.Evidence :=
  fun strict _ w =>
    (ImmutableCopyFile.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
