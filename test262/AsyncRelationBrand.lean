namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : RelationBrand.Tokens × AsyncRelationBrand.Program :=
  asyncRelationBrand% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncRelationBrand.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncRelationBrand.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AsyncRelationBrand.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, AsyncRelationBrand.Pass strict (script strict raw) :=
  AsyncRelationBrand.pass_both bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w AsyncRelationBrand.lex AsyncRelationBrand.parse strict (script strict raw) (BrandCall.Result w) :=
  fun strict _ w =>
    (BrandCall.file (sys := JsProof.Flow.Linear.machine) (w := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
