namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × AtomicImmediate.Program :=
  atomicImmediate% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AtomicImmediate.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : AtomicImmediate.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AtomicImmediate.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, AtomicImmediate.Pass strict (script strict raw) :=
  AtomicImmediate.pass_both bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w AtomicImmediate.lex AtomicImmediate.parse strict (script strict raw)
      (fun p => JsProof.Flow.Runs JsProof.Flow.Linear.machine (AsyncWaitDirect.plan p) 0 p.total 0) :=
  fun strict _ w =>
    (AsyncWaitDirect.file (sys := JsProof.Flow.Linear.machine) (s := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
