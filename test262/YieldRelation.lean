namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : YieldRelation.Tokens × YieldRelation.Program :=
  yieldRelationSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : YieldRelation.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : YieldRelation.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : YieldRelation.verify proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, YieldRelation.Pass strict (script strict raw) :=
  YieldRelation.passBoth bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w YieldRelation.lexAll YieldRelation.parse strict (script strict raw)
      (RelationClient.Executed strict) :=
  fun strict _ w =>
    (RelationClient.file (sys := JsProof.Flow.Linear.machine) (w := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
