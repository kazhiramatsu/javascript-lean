namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × AtomicPause.Program :=
  atomicPause% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AtomicPause.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : AtomicPause.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AtomicPause.checkAs .constructor proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, AtomicPause.PassAs .constructor strict (script strict raw) :=
  AtomicPause.pass_as bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w AtomicPause.lex AtomicPause.parse strict (script strict raw)
      (fun p => p.profile = .constructor ∧ ∃ n, AtomicPauseFile.Evidence p n) :=
  fun strict _ w =>
    (AtomicPauseFile.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
