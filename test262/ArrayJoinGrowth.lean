namespace Case0


def raw := include_str "Case0.raw"
def header := include_str "Case0.header"
def body := include_str "Case0.body"
def proposal : ArrayJoinGrowth.Tokens × ArrayJoinGrowth.Program :=
  arrayJoinGrowthSnapshot% "Case0.body"

theorem bind : raw = header ++ body := by kernel_rfl
theorem comment : headerOK header = true := by kernel_rfl
theorem lex : ArrayJoinGrowth.lexAll body = .ok proposal.1 := by kernel_rfl
theorem parse : ArrayJoinGrowth.parse proposal.1 = some proposal.2 := by kernel_rfl
theorem evaluated : ArrayJoinGrowth.verify proposal.2 = true := by kernel_rfl
theorem proved : ∀ strict, ArrayJoinGrowth.Pass strict (script strict raw) :=
  ArrayJoinGrowth.passBoth bind comment lex parse evaluated

open JsProof.JSCert.Registered in
theorem composed : ∀ (strict : Bool) (W : Type) (w : W),
    Accepted JsProof.Flow.Linear.machine w ArrayJoinGrowth.lexAll ArrayJoinGrowth.parse strict (script strict raw)
      BorrowedJoin.Checked :=
  fun strict _ w =>
    (BorrowedJoin.file (sys := JsProof.Flow.Linear.machine) (s := w)).mp (proved strict)

end Case0
#print axioms Case0.proved
#print axioms Case0.composed
#eval echo Case0.raw
