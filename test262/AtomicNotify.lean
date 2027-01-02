namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × AtomicNotify.Program :=
  atomicNotify% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AtomicNotify.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : AtomicNotify.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AtomicNotify.checkAs false proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, AtomicNotify.PassAs false strict (script strict raw) :=
  AtomicNotify.pass_as bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w AtomicNotify.lex AtomicNotify.parse strict (script strict raw)
      (AsyncWaitNotifyEmpty.Evidence AsyncWaitOrigin.caller AsyncWaitOrigin.key AsyncWaitOrigin.initial false) :=
  fun strict _ w =>
    (AsyncWaitOrigin.boundary (sys := JsProof.Flow.Linear.machine) (w := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
