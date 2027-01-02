namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × AtomicRetry.Program :=
  atomicRetry% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AtomicRetry.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : AtomicRetry.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AtomicRetry.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, AtomicRetry.Pass strict (script strict raw) :=
  AtomicRetry.pass_both bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w AtomicRetry.lex AtomicRetry.parse strict (script strict raw)
      (fun p => ∃ n, AtomicRetryFile.Evidence p n) :=
  fun strict _ w =>
    (AtomicRetryFile.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
