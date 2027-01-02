namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × TemplateCacheRealm.Program :=
  templateCacheRealm% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TemplateCacheRealm.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : TemplateCacheRealm.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TemplateCacheRealm.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TemplateCacheRealm.Pass strict (script strict raw) :=
  TemplateCacheRealm.pass_both bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w
      TemplateCacheRealm.lex TemplateCacheRealm.parse strict (script strict raw)
      (fun p => ∃ r, AsyncMachine.Ends (TemplateRealmFile.program p) () r ()) :=
  fun strict _ w => (TemplateRealmFile.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
