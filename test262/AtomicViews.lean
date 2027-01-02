namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × AtomicViews.Program :=
  atomicViews% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AtomicViews.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : AtomicViews.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AtomicViews.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, AtomicViews.Pass strict (script strict raw) :=
  AtomicViews.pass_both bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w AtomicViews.lex AtomicViews.parse strict (script strict raw)
      (fun p => ∃ n, AtomicViewFile.Evidence p n) :=
  fun strict _ w =>
    (AtomicViewFile.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
