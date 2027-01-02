namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × AsyncAtomicBoundary.Program :=
  asyncAtomicBoundary% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncAtomicBoundary.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncAtomicBoundary.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AsyncAtomicBoundary.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, AsyncAtomicBoundary.Pass strict (script strict raw) :=
  AsyncAtomicBoundary.pass_both bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict little : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w AsyncAtomicBoundary.lex AsyncAtomicBoundary.parse strict (script strict raw)
      (fun p => AsyncWaitBoundary.Evidence p little) :=
  fun strict little _ w =>
    (AsyncWaitBoundary.file (sys := JsProof.Flow.Linear.machine) (w := w) little).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
