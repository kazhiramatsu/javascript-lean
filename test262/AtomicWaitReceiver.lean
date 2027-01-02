namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × AtomicWaitReceiver.Program :=
  atomicWaitReceiver% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AtomicWaitReceiver.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : AtomicWaitReceiver.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AtomicWaitReceiver.checkAs false proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, AtomicWaitReceiver.PassAs false strict (script strict raw) :=
  AtomicWaitReceiver.pass_as bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w AtomicWaitReceiver.lex AtomicWaitReceiver.parse strict (script strict raw)
      (WaitReceiver.Result false) :=
  fun strict _ w =>
    (WaitReceiver.file (sys := JsProof.Flow.Linear.machine) (w := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
