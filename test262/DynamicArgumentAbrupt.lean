namespace Case0

def raw := include_str "Case0.raw"

theorem proved : ∀ strict, DynamicArgumentAbrupt.Pass strict raw :=
  DynamicArgumentAbrupt.sound (by kernel_rfl)

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    AbruptFile.Observation JsProof.Flow.Linear.machine w strict raw :=
  fun strict _ w =>
    (AbruptFile.file JsProof.Flow.Linear.machine w strict raw).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
