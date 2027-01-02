namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × AtomicAccess.Program :=
  atomicAccess% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AtomicAccess.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : AtomicAccess.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AtomicAccess.checkAs .atomics proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, AtomicAccess.PassAs .atomics strict (script strict raw) :=
  AtomicAccess.pass_as bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w AtomicAccess.lex AtomicAccess.parse strict (script strict raw)
      (AtomicGate.Result .atomics) :=
  fun strict _ w =>
    (AtomicGate.file (sys := JsProof.Flow.Linear.machine) (w := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
