namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × AsyncAtomicNotify.Program :=
  asyncAtomicNotify% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AsyncAtomicNotify.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : AsyncAtomicNotify.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AsyncAtomicNotify.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, AsyncAtomicNotify.Pass strict (script strict raw) :=
  AsyncAtomicNotify.pass_both bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w AsyncAtomicNotify.lex AsyncAtomicNotify.parse strict (script strict raw)
      (fun p => ∃ n, AsyncWaitNotify.Evidence AsyncWaitOrigin.caller AsyncWaitOrigin.key
        AsyncWaitOrigin.initial AsyncAtomicDeadline.prototypes AsyncAtomicDeadline.setup p n) :=
  fun strict _ w =>
    (AsyncWaitOrigin.notify (sys := JsProof.Flow.Linear.machine) (w := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
