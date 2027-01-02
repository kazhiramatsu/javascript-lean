namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : Runtime.Tokens × AtomicCell.Program :=
  atomicCell% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : AtomicCell.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : AtomicCell.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : AtomicCell.checkAs false proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, AtomicCell.PassAs false strict (script strict raw) :=
  AtomicCell.pass_as bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w AtomicCell.lex AtomicCell.parse strict (script strict raw)
      (fun p => p.source.sharedStorage = false ∧ ∃ n, AtomicWordFile.Evidence p n) :=
  fun strict _ w =>
    (AtomicWordFile.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
