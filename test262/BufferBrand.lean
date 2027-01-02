namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × BufferBrand.Program :=
  bufferBrand% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : BufferBrand.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : BufferBrand.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : BufferBrand.approved false proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, BufferBrand.Verified false strict (script strict raw) :=
  BufferBrand.verified bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w BufferBrand.lex BufferBrand.parse strict (script strict raw)
      (fun p => p.helper = false ∧ ∃ os, ImmutableBrandFile.Seen p os) :=
  fun strict _ w =>
    (ImmutableBrandFile.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
