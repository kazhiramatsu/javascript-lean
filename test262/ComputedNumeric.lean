namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ComputedNumeric.Tokens × ComputedNumeric.Program :=
  computedNumeric% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ComputedNumeric.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : ComputedNumeric.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ComputedNumeric.check proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ComputedNumeric.Pass strict (script strict raw) :=
  ComputedNumeric.pass_both bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w ComputedNumeric.lex ComputedNumeric.parse strict (script strict raw)
      (fun p => ∃ o, ComputedNumericFile.Executed p o) :=
  fun strict _ w =>
    (ComputedNumericFile.file JsProof.Flow.Linear.machine w).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
