namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × TemplateCacheLoop.Program :=
  templateCacheLoop% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : TemplateCacheLoop.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : TemplateCacheLoop.parse false proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : TemplateCacheLoop.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, TemplateCacheLoop.Pass false strict (script strict raw) :=
  TemplateCacheLoop.pass_both bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w
      TemplateCacheLoop.lex (TemplateCacheLoop.parse false) strict (script strict raw)
      (fun p => AsyncMachine.Ends (TemplateLoopFile.check p) () true ()) :=
  fun strict _ w => (TemplateLoopFile.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
