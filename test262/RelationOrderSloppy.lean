namespace Case0

def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : RelationOrder.Tokens × RelationOrder.Program :=
  relationOrder% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : RelationOrder.lex body = .ok proposal.1 := by kernel_rfl
theorem parse : RelationOrder.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : RelationOrder.succeeds true proposal.2 = true := by kernel_rfl
theorem proved : RelationOrder.Pass false (script false raw) :=
  RelationOrder.pass_sloppy bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w
      RelationOrder.lex RelationOrder.parse false (script false raw)
      (OperandOrder.Finished false) :=
  fun _ w => (OperandOrder.file JsProof.Flow.Linear.machine w).mp proved

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
